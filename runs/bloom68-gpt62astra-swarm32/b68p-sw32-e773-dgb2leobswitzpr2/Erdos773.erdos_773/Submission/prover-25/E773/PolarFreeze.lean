import Submission.E773.PolarAPI

/-! # Freezing the six row curvatures in each of the three pure pieces -/

namespace E773.Piece

open scoped Pointwise

variable {N K : ℕ} (X : Piece N K)

/-- Subtracting a layer interchanges its positive and negative multiplicities. -/
theorem layer_sub (m n r s : ℕ) :
    X.layer m n - X.layer r s = X.layer (m + s) (n + r) := by
  rw [sub_eq_add_neg, show -(X.layer r s) = X.layer s r from neg_sub .., X.layer_add]

/-- Frequencies occurring in a layer at the single time `u`. -/
noncomputable def fixedFreq (m n : ℕ) (u : ℤ) : Finset T :=
  ((X.layer m n).filter fun z => z.1 = u).image Prod.snd

theorem mem_fixedFreq {m n : ℕ} {u : ℤ} {x : T} :
    x ∈ X.fixedFreq m n u ↔ (u, x) ∈ X.layer m n := by
  constructor
  · intro hx
    obtain ⟨⟨a, y⟩, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hp, ht⟩ := Finset.mem_filter.mp hp
    change a = u at ht
    subst a
    exact hp
  · intro hx
    exact Finset.mem_image.mpr ⟨(u, x), Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩

theorem card_fixedFreq_le (hN : 0 < N) (m n : ℕ) (u : ℤ) :
    (X.fixedFreq m n u).card ≤ K ^ (m + n + 3) :=
  Finset.card_image_le.trans (X.packing_fiber hN (a := u) (Finset.filter_subset _ _)
    (fun _ hz => (Finset.mem_filter.mp hz).2))

end E773.Piece

namespace E773.Polar7

open scoped Pointwise BigOperators

private theorem shifts_skip {a x : ℤ} {w : List ℤ} (hx : x ∈ shifts w) :
    x ∈ shifts (a :: w) := Finset.mem_union_left _ hx

private theorem shifts_take {a x : ℤ} {w : List ℤ} (hx : x ∈ shifts w) :
    a + x ∈ shifts (a :: w) := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)

private theorem shifts_zero (w : List ℤ) : (0 : ℤ) ∈ shifts w := by
  induction w with
  | nil => exact Finset.mem_singleton_self _
  | cons _ _ ih => exact shifts_skip ih

private theorem shifts_head (a : ℤ) (w : List ℤ) : a ∈ shifts (a :: w) := by
  simpa only [add_zero] using shifts_take (a := a) (shifts_zero w)

private theorem pair_shifts (v s t m n : ℤ) (i : Fin 6) :
    let p := pairs v s t m n i
    p.1 ∈ shifts [v,s,t,m,n] ∧ p.2 ∈ shifts [v,s,t,m,n] ∧ p.1 + p.2 ∈ shifts [v,s,t,m,n] := by
  fin_cases i <;> dsimp [pairs] <;> refine ⟨?_, ?_, ?_⟩ <;>
    solve_by_elim only [shifts_head, shifts_take, shifts_skip]

/-- The four chosen points for one coefficient give a point in layer `(4,4)`.
Its time is the same signed combination as its frequency. -/
private theorem curv_mem_of_rows {N K : ℕ} (X : Piece N K) {g : Ang → ℤ}
    {x : ℤ → ℤ → T} {E : Finset Ang} {k d v s t m n j u : ℤ}
    (hx : ∀ r e : ℤ, (r,e) ∈ E → (g (r,e) * k, x r e) ∈ X.pts - X.pts)
    (hj : ∀ a ∈ shifts [v,s,t,m,n], (d+a,j) ∈ E) (i : Fin 6)
    (ht : let p := pairs v s t m n i
      g (d+p.1+p.2,j) * k - g (d+p.1,j) * k - g (d+p.2,j) * k + g (d,j) * k = u) :
    let p := pairs v s t m n i
    curv x d p.1 p.2 j ∈ X.fixedFreq 4 4 u := by
  let p := pairs v s t m n i
  obtain ⟨ha, hb, hab⟩ := pair_shifts v s t m n i
  have h₀ : (d,j) ∈ E := by simpa only [add_zero] using hj 0 (shifts_zero _)
  have hsum : (d+p.1+p.2,j) ∈ E := by simpa only [add_assoc] using hj _ hab
  have row (r : ℤ) (hr : (r,j) ∈ E) : (g (r,j) * k, x r j) ∈ X.layer 1 1 :=
    X.diff_subset_layer (hx r j hr)
  have hplane := Finset.add_mem_add (Finset.sub_mem_sub
    (Finset.sub_mem_sub (row _ hsum) (row _ (hj _ ha))) (row _ (hj _ hb))) (row d h₀)
  apply X.mem_fixedFreq.mpr
  rw [← ht]
  simpa only [Prod.mk_sub_mk, Prod.mk_add_mk, curv, X.layer_sub, X.layer_add] using hplane

/-- Select one fiber of the whole label, not a separate subset for each coordinate. -/
private theorem large_label_fiber {α ι β : Type*} [Fintype ι] {A : Finset α} (hA : A.Nonempty)
    (label : α → ι → β) (palette : ι → Finset β) {b : ℕ}
    (hmem : ∀ j ∈ A, ∀ i, label j i ∈ palette i) (hsize : ∀ i, (palette i).card ≤ b) :
    ∃ c : ι → β, ∃ F ⊆ A, A.card ≤ b ^ Fintype.card ι * F.card ∧ ∀ j ∈ F, label j = c := by
  classical
  let B := Fintype.piFinset palette
  let fiber (c : ι → β) := A.filter fun j => label j = c
  have hmap : ∀ j ∈ A, label j ∈ B := fun j hj => Fintype.mem_piFinset.mpr (hmem j hj)
  have hcard : B.card ≤ b ^ Fintype.card ι := by
    rw [Fintype.card_piFinset]
    exact Finset.prod_le_pow_card _ _ b (fun i _ => hsize i)
  obtain ⟨j₀, hj₀⟩ := hA
  obtain ⟨c, -, hmax⟩ := B.exists_max_image (fun u => (fiber u).card) ⟨_, hmap j₀ hj₀⟩
  refine ⟨c, fiber c, Finset.filter_subset _ _, ?_, fun _ hj => (Finset.mem_filter.mp hj).2⟩
  calc
    A.card = ∑ u ∈ B, (fiber u).card := Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _u ∈ B, (fiber c).card := Finset.sum_le_sum hmax
    _ = B.card * (fiber c).card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

private theorem curv_add (f g : ℤ → ℤ → T) (d a b j : ℤ) :
    curv (fun r e => f r e + g r e) d a b j = curv f d a b j + curv g d a b j := by
  simp only [curv, add_sub_add_comm]
  ac_rfl

/-- Freeze the actual chosen frequencies' second differences. There are six pairs
and three pure slots, each in a time fiber of size at most `K^11`. -/
theorem freezeLaw : FreezeLaw := by
  classical
  intro N K X Y Z k P E w hN d v s t m n A hrows
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨∅, by simp, by simp, 0, 0, by simp⟩
  let p := pairs v s t m n
  let time (i : Fin 6) := 2 * (p i).1 * (p i).2 * k
  let piece : Fin 3 → Piece N K := ![X, Y, Z]
  let label (j : ℤ) (q : Fin 6 × Fin 3) : T :=
    curv (![w.xD, w.xU, w.xV] q.2) d (p q.1).1 (p q.1).2 j
  let palette (q : Fin 6 × Fin 3) := (piece q.2).fixedFreq 4 4 (![time q.1, time q.1, 0] q.2)
  have hmem : ∀ j ∈ A, ∀ q, label j q ∈ palette q := by
    rintro j hj ⟨i,c⟩
    fin_cases c
    · apply curv_mem_of_rows X w.d_mem (hrows j hj) i
      dsimp [D, time, p]
      ring
    · apply curv_mem_of_rows Y w.u_mem (hrows j hj) i
      dsimp [U, time, p]
      ring
    · apply curv_mem_of_rows Z w.v_mem (hrows j hj) i
      dsimp [V]
      ring
  have hsize (q : Fin 6 × Fin 3) : (palette q).card ≤ K ^ 11 :=
    (piece q.2).card_fixedFreq_le hN 4 4 _
  obtain ⟨c, F, hFA, hcard, hF⟩ := large_label_fiber hA label palette hmem hsize
  refine ⟨F, hFA, ?_, fun i => c (i,2), fun i => c (i,0) + c (i,1), ?_⟩
  · simpa only [Fintype.card_prod, Fintype.card_fin, ← pow_mul] using hcard
  · intro j hj i
    have hc := hF j hj
    refine ⟨congrFun hc (i,2), ?_⟩
    rw [curv_add]
    exact congrArg₂ (· + ·) (congrFun hc (i,0)) (congrFun hc (i,1))

end E773.Polar7
