import Submission.ApexPaths

/-! # Packing paths in a role-separated link

Color the host vertices by positions, keep one coloring and one pair of outer
endpoints, and greedily pack the resulting link. Congestion is controlled by
counting *distinct segments* at their original positions in the input family.
-/

open Finset Function

namespace Erdos571.ApexPaths

variable {V : Type*}

private def hasRoles {I : Type*} (s : I → V) (c : V → I) : Prop := ∀ i, c (s i) = i

open Classical in
/-- Prescribing the colors along an injection costs exactly `|I| ^ |I|`.
The extra word records the colors that were overwritten. -/
private lemma coloring_count {I : Type*} [Fintype I] [Fintype V] (s : I → V) (hs : Injective s) :
    Fintype.card (V → I) = Fintype.card (I → I) *
      ((univ : Finset (V → I)).bipartiteAbove hasRoles s).card := by
  classical
  rw [← card_univ (α := V → I), ← card_univ (α := I → I), ← card_product]
  apply card_nbij' (fun c : V → I ↦ (c ∘ s, extend s id c))
    (fun a : (I → I) × (V → I) ↦ extend s a.1 a.2)
  · intro c _
    exact mem_product.mpr ⟨mem_univ _, (mem_bipartiteAbove _).mpr
      ⟨mem_univ _, fun i ↦ hs.extend_apply id c i⟩⟩
  · exact fun _ _ ↦ mem_univ _
  · intro c _
    funext x
    by_cases hx : ∃ i, s i = x
    · obtain ⟨i, rfl⟩ := hx
      exact hs.extend_apply (c ∘ s) _ i
    · simp only [extend_apply' _ _ _ hx]
  · rintro ⟨w,c⟩ hc
    have hrole : hasRoles s c := ((mem_bipartiteAbove _).mp (mem_product.mp hc).2).2
    apply Prod.ext
    · funext i
      exact hs.extend_apply w c i
    · funext x
      by_cases hx : ∃ i, s i = x
      · obtain ⟨i, rfl⟩ := hx
        exact (hs.extend_apply id _ i).trans (hrole i).symm
      · simp only [extend_apply' _ _ _ hx]

open Classical in
private lemma exists_coloring {I : Type*} [Fintype I] [Nonempty I] [Fintype V]
    (P : Finset (I → V)) (hinj : ∀ s ∈ P, Injective s) :
    ∃ c : V → I, P.card ≤ Fintype.card (I → I) * (P.bipartiteBelow hasRoles c).card := by
  classical
  let U : Finset (V → I) := univ
  let K := Fintype.card (I → I)
  obtain ⟨c, hmax⟩ := Finite.exists_max (fun d : V → I ↦ (P.bipartiteBelow hasRoles d).card)
  refine ⟨c, Nat.le_of_mul_le_mul_left (c := U.card) ?_ (by simpa only [U, card_univ] using
    (Fintype.card_pos : 0 < Fintype.card (V → I)))⟩
  calc
    U.card * P.card = ∑ _ ∈ P, U.card := by simp [mul_comm]
    _ = ∑ s ∈ P, K * (U.bipartiteAbove hasRoles s).card :=
      sum_congr rfl fun s hs ↦ coloring_count s (hinj s hs)
    _ = K * ∑ s ∈ P, (U.bipartiteAbove hasRoles s).card := (mul_sum ..).symm
    _ = K * ∑ d ∈ U, (P.bipartiteBelow hasRoles d).card := by
      rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    _ ≤ K * (U.card * (P.bipartiteBelow hasRoles c).card) :=
      Nat.mul_le_mul_left _ (U.sum_le_card_nsmul _ _ fun d _ ↦ hmax d)
    _ = U.card * (K * (P.bipartiteBelow hasRoles c).card) := by ac_rfl

/-- Fixed endpoints cost at most the number of ordered vertex pairs. -/
private lemma exists_link [Fintype V] [Nonempty V] {h : ℕ} (T : Finset (Seq V h)) :
    ∃ p q : V, ∃ L : Finset (Seq V h), L ⊆ T ∧ (∀ s ∈ L, s 0 = p) ∧
      (∀ s ∈ L, s (Fin.last h) = q) ∧ T.card ≤ (Fintype.card V)^2 * L.card := by
  classical
  let ends (s : Seq V h) := (s 0, s (Fin.last h))
  let fib (a : V × V) := T.filter (fun s ↦ ends s = a)
  obtain ⟨⟨p,q⟩, hmax⟩ := Finite.exists_max (fun a ↦ (fib a).card)
  refine ⟨p, q, fib (p,q), filter_subset _ _, ?_, ?_, ?_⟩
  · exact fun _ hs ↦ congrArg Prod.fst (mem_filter.mp hs).2
  · exact fun _ hs ↦ congrArg Prod.snd (mem_filter.mp hs).2
  calc
    T.card = ∑ a : V × V, (fib a).card := card_eq_sum_card_fiberwise (fun _ _ ↦ mem_univ _)
    _ ≤ (univ : Finset (V × V)).card * (fib (p,q)).card :=
      sum_le_card_nsmul _ _ _ fun a _ ↦ hmax a
    _ = _ := by simp [pow_two]

private noncomputable def endFiber {h : ℕ} (T : Finset (Seq V h)) (a b : V) : Finset (Seq V h) :=
  open Classical in T.filter (fun t ↦ t 0 = a ∧ t (Fin.last h) = b)

private lemma mem_endFiber {h : ℕ} {T : Finset (Seq V h)} {t : Seq V h} {a b : V} :
    t ∈ endFiber T a b ↔ t ∈ T ∧ t 0 = a ∧ t (Fin.last h) = b := by
  classical exact mem_filter

/-- The exact slice-counted family appearing in `GoodSegs`. -/
private noncomputable def segFiber [DecidableEq V] {h : ℕ} (P : Finset (Seq V h))
    (u l : ℕ) (hu : u+l ≤ h) (a b : V) : Finset (Seq V l) :=
  endFiber (P.image (fun t ↦ seg t u l hu)) a b

private lemma seg_mem_fiber [DecidableEq V] {h : ℕ} {P : Finset (Seq V h)} {t : Seq V h}
    (ht : t ∈ P) {u l : ℕ} {hu : u+l ≤ h} {a b : V}
    (ha : t ⟨u, by omega⟩ = a) (hb : t ⟨u+l, by omega⟩ = b) :
    seg t u l hu ∈ segFiber P u l hu a b := by
  classical
  exact mem_endFiber.mpr ⟨mem_image_of_mem _ ht, by simpa only [seg, Fin.val_zero, Nat.add_zero]
    using ha, hb⟩

private def branches {j : ℕ} (s : Seq V (j+2)) : V × V := (s 1, s ⟨j+1, by omega⟩)

/-- Recover a path from its two apices and its whole middle segment. -/
private lemma eq_of_middle {j : ℕ} {s t : Seq V (j+2)} (hh : s 0 = t 0)
    (ht : s (Fin.last (j+2)) = t (Fin.last (j+2)))
    (hm : seg s 1 j (by omega) = seg t 1 j (by omega)) : s = t := by
  funext k
  by_cases h₀ : k.val = 0
  · rwa [show k = 0 from Fin.ext h₀]
  by_cases h₁ : k.val = j+2
  · rwa [show k = Fin.last (j+2) from Fin.ext h₁]
  have he : 1 + (k.val - 1) = k.val := by omega
  simpa only [seg, he] using congrFun hm ⟨k.val-1, by omega⟩

/-- A prefix and suffix meeting at index `i` determine the path. -/
private lemma eq_of_split {h : ℕ} (i : Fin (h+1)) {s t : Seq V h}
    (hl : seg s 0 i.val (by omega) = seg t 0 i.val (by omega))
    (hr : seg s i.val (h-i.val) (by omega) = seg t i.val (h-i.val) (by omega)) : s = t := by
  funext k
  by_cases hk : k.val ≤ i.val
  · simpa only [seg, Nat.zero_add] using congrFun hl ⟨k.val, by omega⟩
  · have he : i.val + (k.val-i.val) = k.val := by omega
    simpa only [seg, he] using congrFun hr ⟨k.val-i.val, by omega⟩

/-- A subfamily in a common ordered link of the original family. -/
private structure InLink {j : ℕ} (P L : Finset (Seq V (j+2))) (p q : V) : Prop where
  sub : L ⊆ P
  head : ∀ t ∈ L, t 0 = p
  tail : ∀ t ∈ L, t (Fin.last (j+2)) = q

section Link
variable [DecidableEq V] {j F : ℕ} {P L : Finset (Seq V (j+2))} {p q : V}

open Classical in
/-- Fixing both branch vertices fixes the endpoints of a good length-`j` segment. -/
private lemma branch_fiber_le (link : InLink P L p q) (good : GoodSegs P j F)
    (hj : 1 ≤ j) (a : V × V) : (L.filter (fun t ↦ branches t = a)).card ≤ F := by
  classical
  calc
    _ ≤ (segFiber P 1 j (by omega) a.1 a.2).card := by
      apply card_le_card_of_injOn (fun t : Seq V (j+2) ↦ seg t 1 j (by omega))
      · intro t ht
        obtain ⟨ht, he⟩ := mem_filter.mp ht
        apply seg_mem_fiber (link.sub ht)
        · exact congrArg Prod.fst he
        · simpa only [branches, Nat.add_comm 1 j] using congrArg Prod.snd he
      · intro s hs t ht he
        have hs' := (mem_filter.mp hs).1
        have ht' := (mem_filter.mp ht).1
        exact eq_of_middle ((link.head s hs').trans (link.head t ht').symm)
          ((link.tail s hs').trans (link.tail t ht').symm) he
    _ ≤ F := good j hj le_rfl 1 (by omega) a.1 a.2

open Classical in
/-- At an interior middle vertex, both pieces all the way to the apices have
length at most `j`. Taking their product counts the *whole* link fiber. -/
private lemma vertex_fiber_le (link : InLink P L p q) (good : GoodSegs P j F)
    (i : Fin (j+2+1)) (hi₀ : 2 ≤ i.val) (hi₁ : i.val ≤ j) (z : V) :
    (L.filter (fun t ↦ t i = z)).card ≤ F*F := by
  classical
  let A := segFiber P 0 i.val (by omega) p z
  let B := segFiber P i.val (j+2-i.val) (by omega) z q
  calc
    _ ≤ (A ×ˢ B).card := by
      apply card_le_card_of_injOn (fun t : Seq V (j+2) ↦
        (seg t 0 i.val (by omega), seg t i.val (j+2-i.val) (by omega)))
      · intro t ht
        obtain ⟨ht, hz⟩ := mem_filter.mp ht
        apply mem_product.mpr
        constructor
        · apply seg_mem_fiber (u := 0) (link.sub ht) (link.head t ht)
          simpa only [Nat.zero_add] using hz
        · apply seg_mem_fiber (link.sub ht) hz
          simpa only [Nat.add_sub_of_le (show i.val ≤ j+2 by omega), Fin.last] using link.tail t ht
      · intro s _ t _ he
        exact eq_of_split i (congrArg Prod.fst he) (congrArg Prod.snd he)
    _ = A.card * B.card := card_product A B
    _ ≤ F*F := Nat.mul_le_mul (good _ (by omega) hi₁ 0 (by omega) p z)
      (good (j+2-i.val) (by omega) (by omega) i.val (by omega) z q)

/-- Closed conflict neighborhoods include the path itself via its branch pair. -/
private def conflict (s t : Seq V (j+2)) : Prop :=
  branches s = branches t ∨ ∃ i : Fin (j+2+1), 2 ≤ i.val ∧ i.val ≤ j ∧ s i = t i

omit [DecidableEq V] in
private lemma conflict_symm {s t : Seq V (j+2)} : conflict s t → conflict t s := by
  rintro (he | ⟨i, hlo, hhi, he⟩)
  · exact Or.inl he.symm
  · exact Or.inr ⟨i, hlo, hhi, he.symm⟩

open Classical in
private lemma conflict_bound (link : InLink P L p q) (good : GoodSegs P j F)
    (hj : 1 ≤ j) (s : Seq V (j+2)) : (L.filter (conflict s)).card ≤ F + j*(F*F) := by
  classical
  let A := L.filter (fun t ↦ branches t = branches s)
  let J := univ.filter (fun i : Fin (j+2+1) ↦ 2 ≤ i.val ∧ i.val ≤ j)
  let B (i : Fin (j+2+1)) := L.filter (fun t ↦ t i = s i)
  have hJ : J.card ≤ j := calc
    _ ≤ (Icc 2 j).card := card_le_card_of_injOn Fin.val
      (fun _ hi ↦ mem_Icc.mpr (mem_filter.mp hi).2) Fin.val_injective.injOn
    _ ≤ j := by rw [Nat.card_Icc]; omega
  have hU : (J.biUnion B).card ≤ J.card * (F*F) := by
    apply card_biUnion_le_card_mul
    intro i hi
    obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hi
    exact vertex_fiber_le link good i hlo hhi (s i)
  calc
    _ ≤ (A ∪ J.biUnion B).card := by
      apply card_le_card
      intro t ht
      obtain ⟨ht, hc⟩ := mem_filter.mp ht
      rcases hc with he | ⟨i, hlo, hhi, he⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨ht, he.symm⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hlo, hhi⟩,
          mem_filter.mpr ⟨ht, he.symm⟩⟩)
    _ ≤ A.card + (J.biUnion B).card := card_union_le ..
    _ ≤ _ := Nat.add_le_add (branch_fiber_le link good hj (branches s))
      (hU.trans (Nat.mul_le_mul_right _ hJ))

end Link

open Classical in
/-- Greedy selection for any symmetric relation with bounded *closed*
neighborhoods: retaining a point costs at most `D` points including itself. -/
private lemma greedy {α : Type*} (T : Finset α) (r : α → α → Prop) (refl : ∀ a, r a a)
    (symm : ∀ {a b}, r a b → r b a) (D : ℕ) (bound : ∀ a ∈ T, (T.filter (r a)).card ≤ D) :
    ∃ Q ⊆ T, (∀ a ∈ Q, ∀ b ∈ Q, r a b → a = b) ∧ T.card ≤ D*Q.card := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨∅, by simp, by simp, by simp⟩
    let U := T.filter (fun b ↦ ¬r a b)
    have hUT : U ⊆ T := filter_subset _ _
    have hlt : U ⊂ T := filter_ssubset.mpr ⟨a, ha, fun hn ↦ hn (refl a)⟩
    obtain ⟨Q, hQU, sep, hcard⟩ := ih U hlt fun b hb ↦
      (card_le_card (filter_subset_filter (r b) hUT)).trans (bound b (hUT hb))
    have haQ : a ∉ Q := fun h ↦ (mem_filter.mp (hQU h)).2 (refl a)
    refine ⟨insert a Q, insert_subset ha (hQU.trans hUT), ?_, ?_⟩
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hxQ <;> rcases mem_insert.mp hy with rfl | hyQ
      · rfl
      · exact False.elim ((mem_filter.mp (hQU hyQ)).2 hxy)
      · exact False.elim ((mem_filter.mp (hQU hxQ)).2 (symm hxy))
      · exact sep x hxQ y hyQ hxy
    · have hsum : (T.filter (r a)).card + U.card = T.card := card_filter_add_card_filter_not _
      rw [← hsum, card_insert_of_notMem haQ, Nat.mul_succ, Nat.add_comm (D*Q.card)]
      exact Nat.add_le_add (bound a ha) hcard

/-- A uniform fraction of a clean family can be packed after choosing the
two apices. Only the endpoint averaging costs a factor depending on the host. -/
theorem exists_packed (j F : ℕ) (hj : 1 ≤ j) (hF : 1 ≤ F) :
    ∃ S : ℕ, 1 ≤ S ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) (P : Finset (Seq V (j+2))), (∀ s ∈ P, MapPath G (j+2) s) →
      GoodSegs P j F → ∃ p q : V, ∃ Q : Finset (Seq V (j+2)),
        Packed G j p q Q ∧ P.card ≤ S * (Fintype.card V)^2 * Q.card := by
  let K := (j+3)^(j+3)
  let D := F + j*(F*F)
  have hK : 0 < K := by dsimp [K]; positivity
  have hD : 0 < D := by dsimp [D]; omega
  refine ⟨K*D, Nat.mul_pos hK hD, ?_⟩
  intro V _ _ _ G P valid good
  classical
  obtain ⟨c, hc⟩ := exists_coloring (I := Fin (j+2+1)) P (fun s hs ↦ (valid s hs).1)
  let T := P.bipartiteBelow hasRoles c
  have hcT : P.card ≤ K*T.card := by
    simpa only [K, T, Fintype.card_fun, Fintype.card_fin] using hc
  obtain ⟨p, q, L, hLT, head, tail, hcount⟩ := exists_link T
  have link : InLink P L p q := ⟨fun _ ht ↦ ((mem_bipartiteBelow _).mp (hLT ht)).1, head, tail⟩
  have role (s) (hs : s ∈ L) : hasRoles s c := ((mem_bipartiteBelow _).mp (hLT hs)).2
  obtain ⟨Q, hQL, sep, hsize⟩ := greedy L conflict (fun _ ↦ Or.inl rfl) conflict_symm D
    (fun s _ ↦ conflict_bound link good hj s)
  refine ⟨p, q, Q, ?_, ?_⟩
  · refine ⟨fun s hs ↦ valid s (link.sub (hQL hs)), fun s hs ↦ head s (hQL hs),
      fun s hs ↦ tail s (hQL hs), ?_, ?_, ?_⟩
    · intro s hs t ht i k he
      exact (role s (hQL hs) i).symm.trans ((congrArg c he).trans (role t (hQL ht) k))
    · intro s hs t ht ha hb
      exact sep s hs t ht (Or.inl (Prod.ext ha hb))
    · intro s hs t ht i hlo hhi he
      exact sep s hs t ht (Or.inr ⟨i, hlo, hhi, he⟩)
  · calc
      P.card ≤ K*T.card := hcT
      _ ≤ K*((Fintype.card V)^2*L.card) := Nat.mul_le_mul_left _ hcount
      _ ≤ K*((Fintype.card V)^2*(D*Q.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsize)
      _ = K*D*(Fintype.card V)^2*Q.card := by ac_rfl

end Erdos571.ApexPaths
