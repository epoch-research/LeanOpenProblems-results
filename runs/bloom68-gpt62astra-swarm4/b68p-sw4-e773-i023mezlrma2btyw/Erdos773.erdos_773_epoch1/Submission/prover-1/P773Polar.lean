import FormalConjecturesUtil

/-!
# Dense polar slices on the square parameters

The argument uses a short triple of rows, a separated fourth row, and a
short triple of columns. All counting is by intervals and averaging.
-/

namespace P773Polar

open Finset
open scoped Classical

/-- Distance at most `ε` from some integer (without choosing a fundamental domain). -/
def ZNear (x ε : ℝ) : Prop := ∃ n : ℤ, |x - (n : ℝ)| ≤ ε

private theorem best_sum {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℕ) :
    ∃ i ∈ s, ∑ j ∈ s, f j ≤ s.card * f i := by
  obtain ⟨i, hi, h⟩ := s.exists_max_image f hs
  exact ⟨i, hi, s.sum_le_card_nsmul f _ h⟩

private theorem popular {α β : Type*} (s : Finset α) (t : Finset β) (ht : t.Nonempty)
    (r : α → β → Prop) [∀ a b, Decidable (r a b)] : ∃ b ∈ t,
    (∑ a ∈ s, (t.filter (r a)).card) ≤ t.card * (s.filter (fun a => r a b)).card := by
  obtain ⟨b, hb, h⟩ := best_sum t ht (fun b => (s.filter (fun a => r a b)).card)
  exact ⟨b, hb, (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r).le.trans h⟩

/-- The contribution from fibers of size at most `q`, plus the trivial bound on the rest. -/
private theorem mass_bound {α : Type*} (s : Finset α) (f : α → ℕ) (q U : ℕ)
    (hu : ∀ a ∈ s, f a ≤ U) :
    ∑ a ∈ s, f a ≤ s.card * q + (s.filter (fun a => q < f a)).card * U := by
  calc
    _ ≤ ∑ a ∈ s, (q + if q < f a then U else 0) := by
      apply sum_le_sum; intro a ha; split_ifs <;> have := hu a ha <;> omega
    _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp

private theorem three_sorted (s : Finset ℕ) (h : 2 < s.card) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a < b ∧ b < c := by
  let i : Fin s.card := ⟨0, by omega⟩
  let j : Fin s.card := ⟨1, by omega⟩
  let k : Fin s.card := ⟨2, h⟩
  let f := s.orderEmbOfFin rfl
  exact ⟨f i, s.orderEmbOfFin_mem rfl i, f j, s.orderEmbOfFin_mem rfl j,
    f k, s.orderEmbOfFin_mem rfl k, f.strictMono (show i < j from Nat.zero_lt_one),
    f.strictMono (show j < k from Nat.lt_succ_self 1)⟩

private def block (H b : ℕ) : Finset ℕ := Ico (b * H) ((b + 1) * H)

private theorem card_block (H b : ℕ) : (block H b).card = H := by simp [block, add_mul]

private theorem mem_block_div {H : ℕ} (hH : 0 < H) (x : ℕ) : x ∈ block H (x / H) := by
  apply mem_Ico.mpr
  exact ⟨Nat.div_mul_le_self _ _, (Nat.mul_comm H _ ▸ Nat.lt_mul_div_succ x hH)⟩

private theorem block_span {H b x z : ℕ} (hx : x ∈ block H b) (hz : z ∈ block H b) :
    z - x ≤ H := by
  simp only [block, mem_Ico, add_mul, one_mul] at hx hz
  omega

/-- In a family of dense sets of integers, freeze a common short, increasing triple.
`d = M/H` is the number of full blocks; the last block need not be full. -/
private theorem common_triple {M H d : ℕ} (hH : 0 < H) (hd : 0 < d) (hdiv : M / H = d)
    (S : Finset ℕ) (hS : S.Nonempty) (T : ℕ → Finset ℕ)
    (hT : ∀ y ∈ S, ∀ x ∈ T y, x ≤ M) (hdeg : ∀ y ∈ S, 6*d ≤ (T y).card) :
    ∃ x h k : ℕ, ∃ J : Finset ℕ, 0 < h ∧ h < k ∧ k ≤ H ∧ J ⊆ S ∧
      S.card ≤ H^4 * J.card ∧ ∀ y ∈ J, x ∈ T y ∧ x+h ∈ T y ∧ x+k ∈ T y := by
  let B := range (d+1)
  let F (y b : ℕ) := (T y).filter (fun x => x / H = b)
  have hsum (y : ℕ) (hy : y ∈ S) : (T y).card = ∑ b ∈ B, (F y b).card := by
    apply card_eq_sum_card_fiberwise (f := fun x => x / H)
    intro x hx
    apply mem_range.mpr
    rw [← hdiv]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (hT y hy x hx))
  have hsub (y b : ℕ) : F y b ⊆ block H b := by
    intro x hx
    rw [← (mem_filter.mp hx).2]; exact mem_block_div hH x
  obtain ⟨b, _, hb⟩ := best_sum B (show B.Nonempty from ⟨0, mem_range.mpr (by omega)⟩)
    (fun b => ∑ y ∈ S, (F y b).card)
  have hh : S.card * (6*d) ≤ (d+1) * ∑ y ∈ S, (F y b).card := calc
    _ ≤ ∑ y ∈ S, (T y).card := S.card_nsmul_le_sum _ _ hdeg
    _ = ∑ y ∈ S, ∑ j ∈ B, (F y j).card := sum_congr rfl hsum
    _ = ∑ j ∈ B, ∑ y ∈ S, (F y j).card := sum_comm
    _ ≤ _ := by simpa only [B, card_range] using hb
  have hmass : 3*S.card ≤ ∑ y ∈ S, (F y b).card := by
    apply Nat.le_of_mul_le_mul_left (c := 2*d) _ (by omega)
    calc 2*d*(3*S.card) = S.card * (6*d) := by ring
         _ ≤ _ := hh
         _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  let S₂ := S.filter (fun y => 2 < (F y b).card)
  have hs₂ : S.card ≤ S₂.card * H := by
    have := mass_bound S (fun y => (F y b).card) 2 H (fun y _ =>
      (card_le_card (hsub y b)).trans_eq (card_block H b))
    change _ ≤ S.card * 2 + S₂.card * H at this
    omega
  let I := block H b
  let P := I ×ˢ (I ×ˢ I)
  let R (y : ℕ) (t : ℕ × ℕ × ℕ) := t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
    t.1 ∈ T y ∧ t.2.1 ∈ T y ∧ t.2.2 ∈ T y
  have hI : I.Nonempty := card_pos.mp (by simpa only [I, card_block] using hH)
  obtain ⟨t, ht, hpop⟩ := popular S₂ P (nonempty_product.mpr
    ⟨hI, nonempty_product.mpr ⟨hI,hI⟩⟩) R
  let J := S₂.filter (fun y => R y t)
  have hJ : S₂.card ≤ H^3 * J.card := calc
    _ = S₂.card • (1 : ℕ) := by simp
    _ ≤ ∑ y ∈ S₂, (P.filter (R y)).card := by
      apply card_nsmul_le_sum; intro y hy
      obtain ⟨u, hu, v, hv, z, hz, huv, hvz⟩ := three_sorted _ (mem_filter.mp hy).2
      apply card_pos.mpr
      exact ⟨(u,v,z), mem_filter.mpr ⟨mem_product.mpr ⟨hsub y b hu,
        mem_product.mpr ⟨hsub y b hv, hsub y b hz⟩⟩, huv, hvz,
        (mem_filter.mp hu).1, (mem_filter.mp hv).1, (mem_filter.mp hz).1⟩⟩
    _ ≤ _ := by simpa! only [P,I,card_product,card_block,pow_succ,pow_zero,one_mul,
      Nat.mul_assoc,J] using hpop
  have hsize : S.card ≤ H^4 * J.card := calc
    _ ≤ _ := hs₂
    _ ≤ (H^3 * J.card) * H := Nat.mul_le_mul_right _ hJ
    _ = _ := by ring
  have hpos : 0 < J.card := by
    by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hsize; exact hS.ne_empty hsize
  obtain ⟨y, hy⟩ := card_pos.mp hpos
  obtain ⟨ho, hp, _⟩ := (mem_filter.mp hy).2
  have hx := (mem_product.mp ht).1
  have hz := (mem_product.mp (mem_product.mp ht).2).2
  refine ⟨t.1, t.2.1-t.1, t.2.2-t.1, J, by omega, by omega, block_span hx hz,
    (filter_subset ..).trans (filter_subset ..), hsize, ?_⟩
  intro j hj
  obtain ⟨_, _, h₀, h₁, h₂⟩ := (mem_filter.mp hj).2
  simpa only [Nat.add_sub_of_le ho.le, Nat.add_sub_of_le (ho.trans hp).le] using
    (show t.1 ∈ T j ∧ t.2.1 ∈ T j ∧ t.2.2 ∈ T j from ⟨h₀,h₁,h₂⟩)

/-- The one-set version, for the three nearby columns. -/
private theorem short_triple {M L P : ℕ} (hL : 0 < L) (hLM : L ≤ M) (hP : 4*P < L)
    (S : Finset ℕ) (hs : ∀ y ∈ S, y ≤ M) (hdens : M ≤ P*S.card) :
    ∃ y i j : ℕ, 0 < i ∧ i < j ∧ j ≤ L ∧ y ∈ S ∧ y+i ∈ S ∧ y+j ∈ S := by
  let d := M / L
  have hd : 0 < d := Nat.div_pos hLM hL
  have hm : (d+1)*2 < S.card := by
    by_contra! he
    have bad : M < M := calc
      M ≤ P * S.card := hdens
      _ ≤ P * (4*d) := Nat.mul_le_mul_left P (by omega)
      _ = (4*P)*d := by ring
      _ < L*d := Nat.mul_lt_mul_of_pos_right hP hd
      _ = d*L := Nat.mul_comm ..
      _ ≤ M := Nat.div_mul_le_self _ _
    exact bad.false
  obtain ⟨b, _, hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := S) (t := range (d+1)) (f := fun x => x / L)
    (fun x hx => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hs x hx))))
    (by simpa only [card_range] using hm)
  obtain ⟨x, hx, v, hv, z, hz, hxv, hvz⟩ := three_sorted _ hb
  have hblock {u : ℕ} (hu : u ∈ S.filter (fun x => x / L = b)) : u ∈ block L b :=
    (mem_filter.mp hu).2 ▸ mem_block_div hL u
  refine ⟨x,v-x,z-x, by omega, by omega, block_span (hblock hx) (hblock hz),
    (mem_filter.mp hx).1, ?_, ?_⟩
  · simpa only [Nat.add_sub_of_le hxv.le] using (mem_filter.mp hv).1
  · simpa only [Nat.add_sub_of_le (hxv.trans hvz).le] using (mem_filter.mp hz).1

/-- All combinatorial data used by the real/integer calculation. The two near
triples are written in base-plus-offset form. -/
private structure Slice (M L : ℕ) (E : Finset (ℕ × ℕ)) where
  J : Finset ℕ
  x : ℕ
  h : ℕ
  k : ℕ
  z : ℕ
  y₀ : ℕ
  i : ℕ
  j : ℕ
  Jsub : J ⊆ Icc 1 M
  dense : M ≤ L * J.card
  large : ∀ y ∈ J, M ≤ L*y
  xle : x ≤ M
  zle : z ≤ M
  xsteps : 0 < h ∧ h < k ∧ k ≤ L
  ysteps : 0 < i ∧ i < j ∧ j ≤ L
  columns : y₀ ∈ J ∧ y₀+i ∈ J ∧ y₀+j ∈ J
  sep : (M : ℝ)^2 ≤ (L : ℝ) * |(z : ℝ)^2 - (x : ℝ)^2|
  edges : ∀ y ∈ J, (x,y) ∈ E ∧ (x+h,y) ∈ E ∧ (x+k,y) ∈ E ∧ (z,y) ∈ E

/-- Freeze a far row first. On its popular high-degree columns, remove the
interval of radius `d` around that row before looking for the short triple. -/
private theorem select_slice {M K H : ℕ} (hK : 0 < K) (hHK : 16*K ≤ H) (hH : 16 ≤ H)
    (hM : H^8 ≤ M) (E : Finset (ℕ × ℕ)) (he : E ⊆ Icc 1 M ×ˢ Icc 1 M)
    (hdens : M^2 ≤ K*E.card) : Nonempty (Slice M (H^8) E) := by
  let I : Finset ℕ := Icc 1 M
  have hI : I.card = M := by simp [I]
  let d := M / H
  have hHL : H ≤ H^8 := by simpa using (Nat.pow_le_pow_right (by omega : 0 < H)
    (show 1 ≤ 8 by decide))
  have hHM := hHL.trans hM
  have hHp : 0 < H := by omega
  have hMp : 0 < M := by omega
  have hd : 0 < d := Nat.div_pos hHM hHp
  have hdM : d*H ≤ M := Nat.div_mul_le_self _ _
  have hMd : M ≤ 2*H*d := calc
    M ≤ H * (d+1) := (Nat.lt_mul_div_succ M hHp).le
    _ ≤ H * (2*d) := Nat.mul_le_mul_left H (by omega)
    _ = _ := by ring
  let N (y : ℕ) := I.filter (fun x => (x,y) ∈ E)
  have hN (y : ℕ) : (N y).card ≤ M := (card_filter_le ..).trans_eq hI
  have htotal : E.card ≤ ∑ y ∈ I, (N y).card := by
    rw [card_eq_sum_card_fiberwise (s := E) (t := I) (f := Prod.snd)
      (fun p hp => (mem_product.mp (he hp)).2)]
    apply sum_le_sum; intro y _
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨hp', hy⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(mem_product.mp (he hp')).1, hy ▸ hp'⟩
    · intro p hp q hq hpq
      exact Prod.ext hpq ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have hE : 16*d*M ≤ E.card := by
    apply Nat.le_of_mul_le_mul_left _ hK
    calc K * (16*d*M) = (d*(16*K))*M := by ring
         _ ≤ (d*H)*M := by gcongr
         _ ≤ M^2 := by simpa [pow_two] using Nat.mul_le_mul_right M hdM
         _ ≤ _ := hdens
  let Y := I.filter (fun y => 8*d < (N y).card)
  have hY : 8*d ≤ Y.card := by
    have hb := mass_bound I (fun y => (N y).card) (8*d) M (fun y _ => hN y)
    change _ ≤ I.card * (8*d) + Y.card * M at hb
    rw [hI] at hb
    apply Nat.le_of_mul_le_mul_right _ hMp
    linarith [hE.trans (htotal.trans hb)]
  let Y₀ := Y \ range d
  have hY₀ : d ≤ Y₀.card := by
    have := card_le_card_sdiff_add_card (s := Y) (t := range d)
    rw [card_range] at this; change _ ≤ Y₀.card + d at this
    omega
  have hdeg (y : ℕ) (hy : y ∈ Y₀) : 8*d ≤ (N y).card :=
    (mem_filter.mp (mem_sdiff.mp hy).1).2.le
  obtain ⟨z, hz, hpop⟩ := popular Y₀ I (card_pos.mp (hI ▸ hMp)) (fun y x => (x,y) ∈ E)
  let S := Y₀.filter (fun y => (z,y) ∈ E)
  have hs : d*d ≤ M*S.card := calc
    d*d ≤ Y₀.card*d := Nat.mul_le_mul_right d hY₀
    _ ≤ ∑ y ∈ Y₀, (N y).card := Y₀.card_nsmul_le_sum _ _ (fun y hy => by have := hdeg y hy; omega)
    _ ≤ _ := by simpa only [hI] using hpop
  have hsc : d ≤ (2*H)*S.card := by
    apply Nat.le_of_mul_le_mul_left _ hd
    calc d*d ≤ M*S.card := hs
         _ ≤ (2*H*d)*S.card := Nat.mul_le_mul_right _ hMd
         _ = _ := by ring
  let C := Ico (z-d) (z+d)
  have hC : C.card ≤ 2*d := by simp only [C,Nat.card_Ico]; omega
  let T (y : ℕ) := N y \ C
  have hT {y x : ℕ} (hx : x ∈ T y) : x ∈ I ∧ (x,y) ∈ E := mem_filter.mp (mem_sdiff.mp hx).1
  have hspos : S.Nonempty := by
    by_contra! h; simp [h] at hsc; omega
  obtain ⟨x,h,k,J, hh,hk,hkH, hJS,hsize,hrow⟩ := common_triple hHp hd rfl S hspos T
    (fun _ _ _ hx => (mem_Icc.mp (hT hx).1).2) (by
      intro y hy
      have h₁ := hdeg y (mem_filter.mp hy).1
      have h₂ := card_le_card_sdiff_add_card (s := N y) (t := C)
      change _ ≤ (T y).card + C.card at h₂
      omega)
  have hJm : M ≤ (4*H^6)*J.card := calc
    M ≤ 2*H*d := hMd
    _ ≤ 2*H*((2*H)*S.card) := Nat.mul_le_mul_left _ hsc
    _ ≤ 2*H*((2*H)*(H^4*J.card)) := by gcongr
    _ = _ := by ring
  have hL : 32*H^6 ≤ H^8 := calc
    _ ≤ H^2 * H^6 := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by ring
  have hJ₀ {y : ℕ} (hy : y ∈ J) : y ∈ Y₀ := (mem_filter.mp (hJS hy)).1
  have hJsub : J ⊆ I := fun _ hy => (mem_filter.mp (mem_sdiff.mp (hJ₀ hy)).1).1
  obtain ⟨y₀,i,j,hi,hij,hjL,hy₀,hy₁,hy₂⟩ := short_triple (by positivity : 0 < H^8) hM
    (P := 4*H^6) (by
      have hpos : 0 < H^6 := by positivity
      omega) J
    (fun _ hy => (mem_Icc.mp (hJsub hy)).2) hJm
  have hxC := (mem_sdiff.mp (hrow y₀ hy₀).1).2
  have hdist : x+d ≤ z ∨ z+d ≤ x := by simp only [C,mem_Ico] at hxC; omega
  have hzM := (mem_Icc.mp hz).2
  have hxM := (mem_Icc.mp (hT (hrow y₀ hy₀).1).1).2
  have hcoef : (2*H)^2 ≤ H^8 := calc
    _ = 4*H^2 := by ring
    _ ≤ 32*H^6 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hHp (by decide))
    _ ≤ _ := hL
  have hsep : (M : ℝ)^2 ≤ (H^8 : ℕ) * |(z : ℝ)^2 - (x : ℝ)^2| := by
    have hdiff : (d : ℝ)^2 ≤ |(z : ℝ)^2 - (x : ℝ)^2| := by
      rcases hdist with h | h
      · have h' : (x : ℝ) + d ≤ z := by exact_mod_cast h
        have hb := pow_le_pow_left₀ (by positivity : 0 ≤ (x : ℝ) + d) h' 2
        nlinarith [le_abs_self ((z : ℝ)^2 - (x : ℝ)^2), mul_nonneg (Nat.cast_nonneg (α := ℝ) x) (Nat.cast_nonneg d)]
      · have h' : (z : ℝ) + d ≤ x := by exact_mod_cast h
        have hb := pow_le_pow_left₀ (by positivity : 0 ≤ (z : ℝ) + d) h' 2
        nlinarith [neg_le_abs ((z : ℝ)^2 - (x : ℝ)^2), mul_nonneg (Nat.cast_nonneg (α := ℝ) z) (Nat.cast_nonneg d)]
    calc (M : ℝ)^2 ≤ (((2*H)*d : ℕ) : ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left hMd 2
         _ = (((2*H)^2 : ℕ) : ℝ) * (d : ℝ)^2 := by push_cast; ring
         _ ≤ _ := mul_le_mul (by exact_mod_cast hcoef) hdiff (sq_nonneg _) (by positivity)
  refine ⟨⟨J,x,h,k,z,y₀,i,j,hJsub,hJm.trans (Nat.mul_le_mul_right _ (by omega)),
    ?_, hxM,hzM,⟨hh,hk,hkH.trans hHL⟩,⟨hi,hij,hjL⟩,⟨hy₀,hy₁,hy₂⟩,hsep,?_⟩⟩
  · intro y hy
    have hdy : d ≤ y := by have := (mem_sdiff.mp (hJ₀ hy)).2; simpa using this
    exact hMd.trans (Nat.mul_le_mul (by nlinarith [Nat.pow_le_pow_right hHp (show 2 ≤ 8 by decide)]) hdy)
  · intro y hy
    obtain ⟨ha,hb,hc⟩ := hrow y hy
    exact ⟨(hT ha).2,(hT hb).2,(hT hc).2,(mem_filter.mp (hJS hy)).2⟩

/- ### Near-integer arithmetic and the short second difference -/

private theorem abs_mul_bound {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |x*y| ≤ A*B := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem abs_sub_bound {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |x-y| ≤ A+B := (abs_sub _ _).trans (add_le_add hx hy)

private theorem ZNear.mono {x e f : ℝ} (h : ZNear x e) (hef : e ≤ f) : ZNear x f := by
  obtain ⟨n,hn⟩ := h; exact ⟨n,hn.trans hef⟩

private theorem ZNear.sub {x y e f : ℝ} (h : ZNear x e) (h' : ZNear y f) :
    ZNear (x-y) (e+f) := by
  obtain ⟨m,hm⟩ := h; obtain ⟨n,hn⟩ := h'
  refine ⟨m-n, ?_⟩; push_cast
  rw [show x-y-((m:ℝ)-n) = (x-m)-(y-n) by ring]
  exact abs_sub_bound hm hn

private theorem ZNear.add {x y e f : ℝ} (h : ZNear x e) (h' : ZNear y f) :
    ZNear (x+y) (e+f) := by
  obtain ⟨m,hm⟩ := h; obtain ⟨n,hn⟩ := h'
  refine ⟨m+n, ?_⟩; push_cast
  rw [show x+y-((m:ℝ)+n) = (x-m)+(y-n) by ring]
  exact (abs_add_le ..).trans (add_le_add hm hn)

private theorem ZNear.scale {x e : ℝ} (h : ZNear x e) (d : ℕ) :
    ZNear ((d:ℝ)*x) ((d:ℝ)*e) := by
  obtain ⟨n,hn⟩ := h
  refine ⟨(d:ℤ)*n, ?_⟩
  push_cast; rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
  exact mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg d)

private theorem ZNear.shift {x e : ℝ} (h : ZNear x e) (d : ℤ) : ZNear (x-(d:ℝ)) e := by
  obtain ⟨n,hn⟩ := h; refine ⟨n-d, ?_⟩; push_cast; simpa only [sub_sub_sub_cancel_right] using hn

private theorem ZNear.flip {x y e : ℝ} (h : ZNear (x-y) e) : ZNear y (|x|+e) := by
  obtain ⟨n,hn⟩ := h
  refine ⟨-n, ?_⟩; push_cast
  rw [show y - -(n:ℝ) = x - (x-y-n) by ring]
  exact abs_sub_bound le_rfl hn

/-- On the central half interval zero is a closest integer, including at the endpoints. -/
private theorem ZNear.noWrap {x e : ℝ} (h : ZNear x e) (hx : |x| ≤ 1/2) : |x| ≤ e := by
  by_cases he : 1/2 ≤ e
  · exact hx.trans he
  obtain ⟨n,hn⟩ := h
  have hab : |(n:ℝ)| < 1 := calc
    _ = |x - (x-n)| := by ring_nf
    _ ≤ |x|+e := abs_sub_bound le_rfl hn
    _ < _ := by linarith
  have hn₀ := Int.abs_lt_one_iff.mp (show |n| < 1 by exact_mod_cast hab)
  simpa [hn₀] using hn

private def q (u : ℕ) : ℝ := (u : ℝ)^2

private theorem q_nonneg (u : ℕ) : 0 ≤ q u := sq_nonneg _

private theorem q_le {u v : ℕ} (hu : u ≤ v) : q u ≤ q v := by
  unfold q; exact_mod_cast Nat.pow_le_pow_left hu 2

private theorem abs_q_le {u v : ℕ} (hu : u ≤ v) : |q u| ≤ q v := by
  rw [abs_of_nonneg (q_nonneg _)]; exact q_le hu

private def weight (h k : ℕ) : ℕ := h*k*(k-h)

private theorem weight_pos {h k : ℕ} (hh : 0 < h) (hhk : h < k) : 0 < weight h k := by
  dsimp [weight]; exact Nat.mul_pos (Nat.mul_pos hh (hh.trans hhk)) (Nat.sub_pos_of_lt hhk)

private theorem weight_le {h k L : ℕ} (hhk : h < k) (hk : k ≤ L) : weight h k ≤ L^3 := calc
  _ ≤ (L*L)*L := Nat.mul_le_mul (Nat.mul_le_mul (hhk.le.trans hk) hk) (by omega)
  _ = _ := by ring

private def stencil (x h k : ℕ) (f : ℕ → ℝ) : ℝ :=
  h*(f (x+k)-f x) - k*(f (x+h)-f x)

private theorem stencil_q (x : ℕ) {h k : ℕ} (hhk : h < k) :
    stencil x h k q = (weight h k : ℝ) := by
  dsimp [stencil,q,weight]; push_cast [Nat.cast_sub hhk.le]; ring

private theorem stencil_near {f : ℕ → ℝ} {x h k L : ℕ} {v : ℝ} (hv : 0 ≤ v)
    (hh : h ≤ L) (hk : k ≤ L) (h₀ : ZNear (f x) v) (h₁ : ZNear (f (x+h)) v)
    (h₂ : ZNear (f (x+k)) v) : ZNear (stencil x h k f) (4*(L:ℝ)*v) := by
  apply (((h₂.sub h₀).scale h).sub ((h₁.sub h₀).scale k)).mono
  have hhr : (h:ℝ) ≤ L := by exact_mod_cast hh
  have hkr : (k:ℝ) ≤ L := by exact_mod_cast hk
  calc _ = (2*((h:ℝ)+k))*v := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hv

/-- Three nearby columns fit both coefficients of an affine function of `y²`,
modulo integers. The intercept estimate costs one additional factor of `Q`. -/
private theorem lift_columns {M L : ℕ} {E : Finset (ℕ × ℕ)} (s : Slice M L E)
    {C e V R Q : ℝ} (hV : 0 ≤ V) (hQ : 1 ≤ Q) (h₀Q : q s.y₀ ≤ Q)
    (hR : 4*(L:ℝ) ≤ R) (hR₃ : (L:ℝ)^3 ≤ R)
    (hz : ∀ y ∈ s.J, ZNear (C*q y + e) V) :
    ∃ p : ℕ, 0 < p ∧ p ≤ L^3 ∧ ∃ m n : ℤ,
      |(p:ℝ)*C-m| ≤ R*V ∧ |(p:ℝ)*e-n| ≤ 2*R*Q*V := by
  obtain ⟨hi, hij, hjL⟩ := s.ysteps
  obtain ⟨hy, hyi, hyj⟩ := s.columns
  let p := weight s.i s.j
  have hp : p ≤ L^3 := weight_le hij hjL
  have hpr : (p:ℝ) ≤ R := (show (p:ℝ) ≤ (L:ℝ)^3 by exact_mod_cast hp).trans hR₃
  have hst := stencil_near hV (hij.le.trans hjL) hjL (hz _ hy) (hz _ hyi) (hz _ hyj)
    (f := fun y => C*q y + e)
  have hid : stencil s.y₀ s.i s.j (fun y => C*q y + e) = (p:ℝ)*C := calc
    _ = stencil s.y₀ s.i s.j q * C := by simp only [stencil]; ring
    _ = _ := by rw [stencil_q _ hij]
  rw [hid] at hst
  obtain ⟨m,hm⟩ := hst.mono (mul_le_mul_of_nonneg_right hR hV)
  obtain ⟨n,hn⟩ := hz _ hy
  refine ⟨p,weight_pos hi hij,hp,m,(p:ℤ)*n - m*(s.y₀:ℤ)^2,hm,?_⟩
  have hQ' := (zero_le_one.trans hQ)
  have hR' := (Nat.cast_nonneg p).trans hpr
  calc _ = |(p:ℝ)*(C*q s.y₀+e-n) - ((p:ℝ)*C-m)*q s.y₀| := by push_cast; dsimp [q]; ring_nf
       _ ≤ R*V + (R*V)*Q := abs_sub_bound
         (abs_mul_bound (by simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)] using hpr) hn)
         (abs_mul_bound hm (by simpa only [abs_of_nonneg (q_nonneg _)] using h₀Q))
       _ ≤ (R*V)*Q + (R*V)*Q := add_le_add (le_mul_of_one_le_right (mul_nonneg hR' hV) hQ) le_rfl
       _ = _ := by ring

/-- Refine an affine fit to `U` by using the far row and unwrapping on the
central interval. In particular the final error is *divided* by `Q`, not
merely bounded by a small multiple of `w`. -/
private theorem refine_affine {M L : ℕ} {E : Finset (ℕ × ℕ)} (s : Slice M L E)
    (U : ℕ → ℝ) {Q R w : ℝ} (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hw : 0 ≤ w)
    (hR₁ : 4*(L:ℝ) ≤ R) (hR₃ : (L:ℝ)^3 ≤ R)
    (hsmall : 10*R^2*Q^2*w ≤ 1/2) (hq : ∀ y ∈ s.J, q y ≤ Q)
    (a : ℤ) (ha : |(a:ℝ)| ≤ Q) (hsep : Q ≤ R*|(a:ℝ)|)
    (D : ℕ) (hDp : 0 < D) (hD : D ≤ L^3) (t b τ γ : ℝ)
    (hshort : ∀ y ∈ s.J, ZNear ((D:ℝ)*U y-t*q y-b) (R*w))
    (hfar : ∀ y ∈ s.J, ZNear ((a:ℝ)*U y-τ*q y-γ) (2*w)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ L^6 ∧ ∃ α β : ℝ, ∀ y ∈ s.J,
      ZNear ((d:ℝ)*U y-α*q y-β) (2*R^3*w/Q) := by
  let C := (D:ℝ)*τ - (a:ℝ)*t
  let e := (D:ℝ)*γ - (a:ℝ)*b
  let u (y : ℕ) (l : ℤ) := (D:ℝ)*U y - t*q y - b - l
  let V := 3*R*Q*w
  have hQp : 0 < Q := zero_lt_one.trans_le hQ
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hDr : (D:ℝ) ≤ R := (show (D:ℝ) ≤ (L:ℝ)^3 by exact_mod_cast hD).trans hR₃
  have cross (y : ℕ) (hy : y ∈ s.J) (l : ℤ) :
      ZNear ((a:ℝ)*u y l - (C*q y+e)) (2*R*w) := by
    have h := ((hfar y hy).scale D).shift (a*l)
    have hid : (a:ℝ)*u y l - (C*q y+e) = (D:ℝ)*((a:ℝ)*U y-τ*q y-γ) - ((a*l:ℤ):ℝ) := by
      dsimp [u,C,e]; push_cast; ring
    rw [hid]; apply h.mono
    calc (D:ℝ)*(2*w) ≤ R*(2*w) := mul_le_mul_of_nonneg_right hDr (by positivity)
         _ = _ := by ring
  have hC (y : ℕ) (hy : y ∈ s.J) : ZNear (C*q y+e) V := by
    obtain ⟨l,hl⟩ := hshort y hy
    apply (cross y hy l).flip.mono
    calc |(a:ℝ)*u y l| + 2*R*w ≤ Q*(R*w) + 2*R*w :=
           add_le_add (abs_mul_bound ha hl) le_rfl
         _ ≤ _ := by dsimp [V]; linarith only [le_mul_of_one_le_right (mul_nonneg hRp.le hw) hQ]
  have hV : 0 ≤ V := by dsimp [V]; positivity
  obtain ⟨p,hp₀,hp,m,n,hm,hn⟩ := lift_columns s hV hQ (hq _ s.columns.1) hR₁ hR₃ hC
  let θ := (p:ℝ)*C-m
  let δ := (p:ℝ)*e-n
  let α := (p:ℝ)*t + θ/(a:ℝ)
  let β := (p:ℝ)*b + δ/(a:ℝ)
  have hpr : (p:ℝ) ≤ R := (show (p:ℝ) ≤ (L:ℝ)^3 by exact_mod_cast hp).trans hR₃
  have habp : |(p:ℝ)| ≤ R := by rwa [abs_of_nonneg (Nat.cast_nonneg p)]
  have ha₀ : (a:ℝ) ≠ 0 := by intro h; rw [h,abs_zero,mul_zero] at hsep; linarith
  refine ⟨p*D,Nat.mul_pos hp₀ hDp, (Nat.mul_le_mul hp hD).trans_eq (by ring), α, β, ?_⟩
  intro y hy
  obtain ⟨l,hl⟩ := hshort y hy
  let v := (p:ℝ)*(a:ℝ)*u y l - θ*q y - δ
  have hv : ZNear v (2*R^2*w) := by
    have h := ((cross y hy l).scale p).shift (-(m*(y:ℤ)^2+n))
    have hid : v = (p:ℝ)*((a:ℝ)*u y l - (C*q y+e)) - ((-(m*(y:ℤ)^2+n):ℤ):ℝ) := by
      dsimp [v,θ,δ,q]; push_cast; ring
    rw [hid]; apply h.mono
    calc (p:ℝ)*(2*R*w) ≤ R*(2*R*w) := mul_le_mul_of_nonneg_right hpr (by positivity)
         _ = _ := by ring
  have hreal : |v| ≤ 2*R^2*w := hv.noWrap (calc
    |v| ≤ (R*Q)*(R*w) + (R*V)*Q + 2*R*Q*V := abs_sub_bound (abs_sub_bound
      (abs_mul_bound (abs_mul_bound habp ha) hl) (abs_mul_bound hm
        (by simpa only [abs_of_nonneg (q_nonneg y)] using hq y hy))) hn
    _ ≤ 10*R^2*Q^2*w := by
      dsimp [V]; linarith only [le_mul_of_one_le_right (by positivity : 0 ≤ R^2*Q*w) hQ]
    _ ≤ _ := hsmall)
  refine ⟨(p:ℤ)*l, ?_⟩
  let r := ((p*D:ℕ):ℝ)*U y - α*q y - β - (((p:ℤ)*l:ℤ):ℝ)
  have hid : (a:ℝ)*r = v := by
    dsimp [r,α,β,v,u]; push_cast; field_simp; ring
  have hprod : |(a:ℝ)| *|r| ≤ 2*R^2*w := by rwa [← abs_mul,hid]
  change |r| ≤ 2*R^3*w/Q
  apply (le_div_iff₀ hQp).mpr
  calc |r| *Q ≤ |r| *(R*|(a:ℝ)|) := mul_le_mul_of_nonneg_left hsep (abs_nonneg _)
       _ = R*(|(a:ℝ)| *|r|) := by ring
       _ ≤ R*(2*R^2*w) := mul_le_mul_of_nonneg_left hprod hRp.le
       _ = _ := by ring

/-- The polar expression tested on each edge. -/
def polarPhase (A B : ℕ → ℝ) (c c' : ℝ) (x y : ℕ) : ℝ :=
  ((x:ℝ)^2-(y:ℝ)^2)*(A x+A y+c) - ((x:ℝ)^2+(y:ℝ)^2)*(B x-B y+c')

/-- A single role has an affine-in-square fit after multiplication by `k²`,
up to the constant `λ` and an integer depending on `k`. -/
def PolarFit (F : ℕ → ℝ) (J : Finset ℕ) (D : ℤ) (ε : ℝ) : Prop :=
  ∃ α β lam : ℝ, ∀ k ∈ J,
    ZNear ((k:ℝ)^2 * ((D:ℝ)*F k - α*(k:ℝ)^2 - β) - lam) ε

private def row (U V T : ℕ → ℝ) (x y : ℕ) := T x - V y + q x * U y - q y * U x

private theorem phase_eq_row (A B : ℕ → ℝ) (c c' : ℝ) (x y : ℕ) :
    polarPhase A B c c' x y = row (fun z => A z+B z) (fun z => q z*(A z-B z+c+c'))
      (fun z => q z*(A z-B z+c-c')) x y := by
  dsimp [polarPhase,row,q]; ring

/-- Subtract the base row from the far row. Apply the short stencil to the
other three rows, eliminating their large, linear-in-the-base coefficient. -/
private theorem fit_sum {M L : ℕ} {E : Finset (ℕ × ℕ)} (s : Slice M L E)
    (hL : 2 ≤ L) (hM : 1 ≤ M) (U V T : ℕ → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (hsmall : 10*((L:ℝ)^3)^2*(q M)^2*w ≤ 1/2)
    (he : ∀ x y, (x,y) ∈ E → ZNear (row U V T x y) w) :
    ∃ d : ℕ, 0 < d ∧ d ≤ L^6 ∧ ∃ α β : ℝ, ∀ y ∈ s.J,
      ZNear ((d:ℝ)*U y-α*q y-β) (2*(L:ℝ)^9*w/q M) := by
  let R := (L:ℝ)^3
  have hQ : 1 ≤ q M := by simpa only [q,Nat.cast_one,one_pow] using q_le hM
  have hLr : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hsquare := q_le hL
  norm_num [q] at hsquare
  have h4 : 4*(L:ℝ) ≤ R := calc
    _ ≤ (L:ℝ)^2 * (L:ℝ) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hsquare) (Nat.cast_nonneg _)
    _ = _ := by dsimp [R]; ring
  have hR : 1 ≤ R := by linarith only [hLr,h4]
  have hq (y : ℕ) (hy : y ∈ s.J) : q y ≤ q M := q_le (mem_Icc.mp (s.Jsub hy)).2
  let a := (s.z:ℤ)^2 - (s.x:ℤ)^2
  have hac : (a:ℝ) = q s.z - q s.x := by simp [a,q]
  have ha : |(a:ℝ)| ≤ q M := by
    rw [hac,abs_le]; constructor <;> linarith only [q_nonneg s.x,q_nonneg s.z,q_le s.xle,q_le s.zle]
  have hs : q M ≤ R*|(a:ℝ)| := calc
    _ ≤ (L:ℝ)*|(a:ℝ)| := by rw [hac]; exact s.sep
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hLr,h4]) (abs_nonneg _)
  let τ := U s.z-U s.x
  let γ := T s.x-T s.z
  have hfar (y : ℕ) (hy : y ∈ s.J) : ZNear ((a:ℝ)*U y-τ*q y-γ) (2*w) := by
    obtain ⟨he₀,_,_,he₃⟩ := s.edges y hy
    convert (he _ _ he₃).sub (he _ _ he₀) using 1
    · dsimp [τ,γ,row]; rw [hac]; ring
    · ring
  let D := weight s.h s.k
  let t := stencil s.x s.h s.k U
  let b := -stencil s.x s.h s.k T
  obtain ⟨hh,hhk,hk⟩ := s.xsteps
  have hshort (y : ℕ) (hy : y ∈ s.J) : ZNear ((D:ℝ)*U y-t*q y-b) (R*w) := by
    obtain ⟨he₀,he₁,he₂,_⟩ := s.edges y hy
    have h := stencil_near (f := fun x => row U V T x y) hw (hhk.le.trans hk) hk
      (he _ _ he₀) (he _ _ he₁) (he _ _ he₂)
    convert h.mono (mul_le_mul_of_nonneg_right h4 hw) using 1
    dsimp only [D,t,b]; rw [← stencil_q s.x hhk]; dsimp [stencil,row]; ring
  have hf := refine_affine s U hQ hR hw h4 le_rfl hsmall hq a ha hs D (weight_pos hh hhk)
    (weight_le hhk hk) t b τ γ hshort hfar
  simpa only [R, ← pow_mul, Nat.reduceMul] using hf

/-- Substitution in the base row recovers `k²` times the difference role.
Adding and subtracting from the sum role gives the two separate fits. -/
private theorem split_roles {M L : ℕ} {E : Finset (ℕ × ℕ)} (s : Slice M L E)
    (A B : ℕ → ℝ) (c c' : ℝ) {w v : ℝ} (hv : 0 ≤ v) (hQ : 0 < q M)
    (d : ℕ) (α β : ℝ)
    (hU : ∀ y ∈ s.J, ZNear ((d:ℝ)*(A y+B y)-α*q y-β) (v/q M))
    (hbase : ∀ y ∈ s.J, ZNear (polarPhase A B c c' s.x y) w) :
    PolarFit A s.J (2*(d:ℤ)) (2*v+d*w) ∧ PolarFit B s.J (2*(d:ℤ)) (2*v+d*w) := by
  let γ := q s.x * α - (d:ℝ)*(c+c'+A s.x+B s.x)
  let lam := (d:ℝ)*(q s.x*(A s.x-B s.x+c-c')) + q s.x*β
  let res (y : ℕ) := (d:ℝ)*(A y+B y) - α*q y - β
  have mult (y : ℕ) (hy : y ∈ s.J) (z : ℕ) (hz : z ≤ M) : ZNear (q z * res y) v := by
    have h := (hU y hy).scale (z^2)
    have hcast : ((z^2:ℕ):ℝ) = q z := by simp [q]
    rw [hcast] at h
    apply h.mono
    calc q z*(v/q M) ≤ q M*(v/q M) := mul_le_mul_of_nonneg_right (q_le hz) (by positivity)
         _ = _ := by field_simp
  have hs (y : ℕ) (hy : y ∈ s.J) : ZNear (q y*((d:ℝ)*(A y-B y)-γ)-lam) (v+d*w) := by
    have h := (mult y hy s.x s.xle).sub ((hbase y hy).scale d)
    convert h using 1
    dsimp only [γ,lam,res]; rw [phase_eq_row]; dsimp [row]; ring
  have hyU (y : ℕ) (hy : y ∈ s.J) := mult y hy y (mem_Icc.mp (s.Jsub hy)).2
  constructor
  · refine ⟨α,β+γ,lam,?_⟩
    intro y hy
    change ZNear (q y * (((2*(d:ℤ):ℤ):ℝ)*A y-α*q y-(β+γ)) - lam) _
    convert (hyU y hy).add (hs y hy) using 1
    · dsimp only [res]; push_cast; ring
    · ring
  · refine ⟨α,β-γ,-lam,?_⟩
    intro y hy
    change ZNear (q y * (((2*(d:ℤ):ℤ):ℝ)*B y-α*q y-(β-γ)) - -lam) _
    convert (hyU y hy).sub (hs y hy) using 1
    · dsimp only [res]; push_cast; ring
    · ring

private theorem PolarFit.mono {F : ℕ → ℝ} {J : Finset ℕ} {d : ℤ} {v w : ℝ}
    (h : PolarFit F J d v) (hle : v ≤ w) : PolarFit F J d w := by
  obtain ⟨α,β,l,h⟩ := h; exact ⟨α,β,l,fun y hy => (h y hy).mono hle⟩

/-- Explicit quantitative dense polar-slice lemma. A common set `J` and even
one common positive multiplier work simultaneously for both separate roles.
The constants of the affine fits are allowed to depend on the role. -/
theorem dense_polar_slice_1024 {M K : ℕ} (hK : 2 ≤ K) (hM : K^1024 ≤ M)
    (A B : ℕ → ℝ) (c c' w : ℝ) (E : Finset (ℕ × ℕ))
    (he : E ⊆ Icc 1 M ×ˢ Icc 1 M) (hdens : M^2 ≤ K*E.card)
    (hw : 0 ≤ w) (hsmall : (K:ℝ)^1024*(M:ℝ)^4*w ≤ 1/10)
    (hphase : ∀ x y : ℕ, (x,y) ∈ E → ZNear (polarPhase A B c c' x y) w) :
    ∃ J : Finset ℕ, J ⊆ Icc 1 M ∧ M ≤ K^1024*J.card ∧ (∀ k ∈ J, M ≤ K^1024*k) ∧
      ∃ D : ℤ, 1 ≤ D ∧ D ≤ (K:ℤ)^1024 ∧
        PolarFit A J D ((K:ℝ)^1024*w) ∧ PolarFit B J D ((K:ℝ)^1024*w) := by
  let H := K^8
  let L := H^8
  have hHK : 16*K ≤ H := calc
    _ ≤ K^7*K := Nat.mul_le_mul_right _ ((by decide : 16 ≤ 2^7).trans (Nat.pow_le_pow_left hK 7))
    _ = _ := rfl
  have hH : 16 ≤ H := by omega
  have hHp : 0 < H := by omega
  have hHL : H ≤ L := by simpa only [pow_one] using Nat.pow_le_pow_right hHp (show 1 ≤ 8 by decide)
  have hL : 16 ≤ L := hH.trans hHL
  have hLp : 0 < L := by omega
  have hpow : L^16 = K^1024 := by simp only [L,H,← pow_mul]
  have hLK : L ≤ K^1024 := by rw [← hpow]; simpa using Nat.pow_le_pow_right hLp (show 1 ≤ 16 by decide)
  have hLM := hLK.trans hM
  have hbudget : 10*L^9 ≤ K^1024 := calc
    _ ≤ L*L^9 := Nat.mul_le_mul_right _ (by omega)
    _ = L^10 := by ring
    _ ≤ L^16 := Nat.pow_le_pow_right hLp (by decide)
    _ = _ := hpow
  have h69 : L^6 ≤ L^9 := Nat.pow_le_pow_right hLp (by decide)
  have hcoef : 10*((L:ℝ)^3)^2 ≤ (K:ℝ)^1024 := by
    rw [← pow_mul]; exact_mod_cast (Nat.mul_le_mul_left 10 h69).trans hbudget
  have hsmall' : 10*((L:ℝ)^3)^2*(q M)^2*w ≤ 1/2 := calc
    _ ≤ (K:ℝ)^1024*(q M)^2*w := by gcongr
    _ = (K:ℝ)^1024*(M:ℝ)^4*w := by simp only [q,← pow_mul]
    _ ≤ 1/10 := hsmall
    _ ≤ _ := by norm_num
  obtain ⟨s⟩ := select_slice (by omega : 0 < K) hHK hH hLM E he hdens
  change Slice M L E at s
  obtain ⟨d,hdp,hd,α,β,hU⟩ := fit_sum s (by omega) (by omega)
    (fun z => A z+B z) (fun z => q z*(A z-B z+c+c')) (fun z => q z*(A z-B z+c-c'))
    hw hsmall' (by intro x y h; rw [← phase_eq_row]; exact hphase _ _ h)
  have hQp : 0 < q M := by
    dsimp [q]
    have : 0 < M := by omega
    positivity
  have ⟨hA,hB⟩ := split_roles s A B c c' (by positivity : 0 ≤ 2*(L:ℝ)^9*w) hQp d α β hU
    (fun y hy => hphase _ _ (s.edges y hy).1)
  have hden : 2*d ≤ K^1024 := by omega
  have htol : 2*(2*(L:ℝ)^9*w)+(d:ℝ)*w ≤ (K:ℝ)^1024*w := calc
    _ = (4*(L:ℝ)^9+d)*w := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show 4*L^9+d ≤ K^1024 by omega)) hw
  exact ⟨s.J,s.Jsub,s.dense.trans (Nat.mul_le_mul_right _ hLK),
    fun k hk => (s.large k hk).trans (Nat.mul_le_mul_right _ hLK), 2*(d:ℤ),
    by exact_mod_cast (show 1 ≤ 2*d by omega), by exact_mod_cast hden, hA.mono htol,hB.mono htol⟩

/-- Dense polar-slice lemma, in single-exponent existence form.
The density is written without division: `M^2 ≤ K * E.card`. -/
theorem dense_polar_slice :
    ∃ C : ℕ, ∀ {M K : ℕ}, 2 ≤ K → K^C ≤ M →
      ∀ (A B : ℕ → ℝ) (c c' w : ℝ) (E : Finset (ℕ × ℕ)),
        E ⊆ Icc 1 M ×ˢ Icc 1 M → M^2 ≤ K*E.card →
        0 ≤ w → (K:ℝ)^C*(M:ℝ)^4*w ≤ 1/10 →
        (∀ x y : ℕ, (x,y) ∈ E → ZNear (polarPhase A B c c' x y) w) →
        ∃ J : Finset ℕ, J ⊆ Icc 1 M ∧ M ≤ K^C*J.card ∧ (∀ k ∈ J, M ≤ K^C*k) ∧
          ∃ D : ℤ, 1 ≤ D ∧ D ≤ (K:ℤ)^C ∧
            PolarFit A J D ((K:ℝ)^C*w) ∧ PolarFit B J D ((K:ℝ)^C*w) :=
  ⟨1024, fun hK hM => dense_polar_slice_1024 hK hM⟩

end P773Polar
