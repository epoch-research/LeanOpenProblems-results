import Submission.Proof.Finite713Basics

/-! Universal capacity-three gadget arguments. Nothing here assumes a finite,
bipartite, colored, or geometrically represented target graph. -/
namespace Finite713
universe u v
variable {α : Type u} {β : Type v}
variable {F : SimpleGraph α} {G : SimpleGraph β}

/-- The middle, not the endpoints, has two other preimages within the lock. -/
theorem lock_middle_saturated (hG : OppositeDiagonal G) (f : F →g G)
    (hcap : Capacity3 f) (s : Fin 9 → α) (hs : LockCertificate F s) :
    ∃ i j : Fin 9, (1 : Fin 9) ≠ i ∧ (1 : Fin 9) ≠ j ∧ i ≠ j ∧
      f (s 1) = f (s i) ∧ f (s 1) = f (s j) := by
  rcases hs with ⟨hinj, h01, h12, h34, h45, h67, h78, h03, h14, h25, h06, h17, h28⟩
  have hA := hG (f (s 0)) (f (s 1)) (f (s 4)) (f (s 3))
    (f.map_adj h01) (f.map_adj h14) (f.map_adj h34.symm) (f.map_adj h03.symm)
  have hB := hG (f (s 2)) (f (s 1)) (f (s 4)) (f (s 5))
    (f.map_adj h12.symm) (f.map_adj h14) (f.map_adj h45) (f.map_adj h25.symm)
  have hC := hG (f (s 0)) (f (s 1)) (f (s 7)) (f (s 6))
    (f.map_adj h01) (f.map_adj h17) (f.map_adj h67.symm) (f.map_adj h06.symm)
  have hD := hG (f (s 2)) (f (s 1)) (f (s 7)) (f (s 8))
    (f.map_adj h12.symm) (f.map_adj h17) (f.map_adj h78) (f.map_adj h28.symm)
  have hbad : ¬(f (s 0) = f (s 2) ∧ f (s 0) = f (s 4) ∧ f (s 0) = f (s 7)) := by
    rintro ⟨h02, h04, h07⟩
    exact hcap (s 0) (s 2) (s 4) (s 7)
      ((by decide : Distinct4 (0 : Fin 9) 2 4 7).map hinj) h02 h04 h07
  rcases hA with h04 | h13 <;> rcases hB with h24 | h15 <;>
    rcases hC with h07 | h16 <;> rcases hD with h27 | h18
  all_goals first
    | exact ⟨3, 5, by decide, by decide, by decide, h13, h15⟩
    | exact ⟨3, 6, by decide, by decide, by decide, h13, h16⟩
    | exact ⟨3, 8, by decide, by decide, by decide, h13, h18⟩
    | exact ⟨5, 6, by decide, by decide, by decide, h15, h16⟩
    | exact ⟨5, 8, by decide, by decide, by decide, h15, h18⟩
    | exact ⟨6, 8, by decide, by decide, by decide, h16, h18⟩
    | exact False.elim (hbad (by aesop))

/-- Whole-fiber capacity excludes every vertex outside all nine lock vertices. -/
theorem lock_middle_ne_outside (hG : OppositeDiagonal G) (f : F →g G)
    (hcap : Capacity3 f) (s : Fin 9 → α) (hs : LockCertificate F s)
    (x : α) (hout : ∀ i, s i ≠ x) : f (s 1) ≠ f x := by
  obtain ⟨i, j, h1i, h1j, hij, hei, hej⟩ := lock_middle_saturated hG f hcap s hs
  intro he
  exact hcap (s 1) (s i) (s j) x
    ⟨fun h => h1i (hs.1 h), fun h => h1j (hs.1 h), hout 1,
      fun h => hij (hs.1 h), hout i, hout j⟩ hei hej he

/-- A primitive diagonal with its opposite corner outside the whole lock. -/
theorem primitive_diagonal (hG : OppositeDiagonal G) (f : F →g G)
    (hcap : Capacity3 f) (s : Fin 9 → α) (hs : LockCertificate F s)
    (x y helper : α) (hout : ∀ i, s i ≠ helper)
    (h1 : F.Adj x (s 1)) (h2 : F.Adj (s 1) y)
    (h3 : F.Adj y helper) (h4 : F.Adj helper x) : f x = f y := by
  rcases hG (f x) (f (s 1)) (f y) (f helper)
    (f.map_adj h1) (f.map_adj h2) (f.map_adj h3) (f.map_adj h4) with h | h
  · exact h
  · exact False.elim (lock_middle_ne_outside hG f hcap s hs helper hout h)

/-- A post-fold square, with a separate full auxiliary triple. Only the two
transmitted endpoints are identified; the middle is NOT given another lock. -/
theorem virtual_join (hG : OppositeDiagonal G) (f : F →g G) (hcap : Capacity3 f)
    (u v b a0 a1 a2 : α) (hd : Distinct4 a0 a1 a2 b)
    (hub : F.Adj u b) (hbv : F.Adj b v) (hva : F.Adj v a2) (hau : F.Adj a0 u)
    (h01 : f a0 = f a1) (h21 : f a2 = f a1) : f u = f v := by
  have h02 : f a0 = f a2 := h01.trans h21.symm
  have hva0 : G.Adj (f v) (f a0) := by rw [h02]; exact f.map_adj hva
  rcases hG (f u) (f b) (f v) (f a0)
    (f.map_adj hub) (f.map_adj hbv) hva0 (f.map_adj hau) with h | h
  · exact h
  · exact False.elim (hcap a0 a1 a2 b hd h01 h02 h.symm)

/-- Four distinct positions give an injective four-element vector. -/
theorem Distinct4.vector_injective {a b c d : α} (h : Distinct4 a b c d) :
    Function.Injective (![a,b,c,d] : Fin 4 → α) := by
  rcases h with ⟨hab, hac, had, hbc, hbd, hcd⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- A usual cardinality bound on complete fibers implies our explicit predicate. -/
theorem capacity3_of_fiber_card [Finite α] (f : α → β)
    (h : ∀ z, Nat.card {x // f x = z} ≤ 3) : Capacity3 f := by
  classical
  intro a b c d hd hab hac had
  let k : Fin 4 → {x // f x = f a} := fun i =>
    ⟨![a,b,c,d] i, by fin_cases i <;> simp_all⟩
  have hk : Function.Injective k := by
    intro i j he
    exact hd.vector_injective (congrArg Subtype.val he)
  have hc := Nat.card_le_card_of_injective k hk
  have hz := h (f a)
  norm_num at hc
  omega

/-- An ordinary injective clone assignment bounds WHOLE fibers, not each shore. -/
theorem fiber_card_le_of_clone_injective [Finite α] {n : ℕ} (f : α → β) (c : α → Fin n)
    (hinj : Function.Injective (fun x => (f x, c x))) :
    ∀ z, Nat.card {x // f x = z} ≤ n := by
  intro z
  have hi : Function.Injective (fun x : {a // f a = z} => c x.val) := by
    intro a b he
    apply Subtype.ext
    exact hinj (Prod.ext (a.property.trans b.property.symm) he)
  simpa using Nat.card_le_card_of_injective _ hi

/-- All eight oriented edges of the actual Mathlib 4-cycle. -/
theorem cycle4_edge_cases : ∀ i j : Fin 4, (SimpleGraph.cycleGraph 4).Adj i j →
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
    (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 2) ∨ (i = 0 ∧ j = 3) := by decide

/-- Bridge from ordinary C4-freeness to the diagonal interface. -/
theorem oppositeDiagonal_of_c4_free (h : (SimpleGraph.cycleGraph 4).Free G) :
    OppositeDiagonal G := by
  intro a b c d hab hbc hcd hda
  by_contra hn
  have hac : a ≠ c := fun he => hn (Or.inl he)
  have hbd : b ≠ d := fun he => hn (Or.inr he)
  let k : SimpleGraph.Copy (SimpleGraph.cycleGraph 4) G := {
    toHom := {
      toFun := ![a,b,c,d]
      map_rel' := by
        intro i j hij
        rcases cycle4_edge_cases i j hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
          ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        all_goals first | exact hab | exact hbc | exact hcd | exact hda |
          exact hab.symm | exact hbc.symm | exact hcd.symm | exact hda.symm }
    injective' := (show Distinct4 a b c d from
      ⟨hab.ne, hac, hda.ne.symm, hbc.ne, hbd, hcd.ne⟩).vector_injective }
  exact h ⟨k⟩

theorem c4_free_of_oppositeDiagonal (h : OppositeDiagonal G) :
    (SimpleGraph.cycleGraph 4).Free G := by
  rintro ⟨k⟩
  have he := h (k 0) (k 1) (k 2) (k 3)
    (k.toHom.map_adj (by decide)) (k.toHom.map_adj (by decide))
    (k.toHom.map_adj (by decide)) (k.toHom.map_adj (by decide))
  rcases he with he | he
  · exact (by decide : (0 : Fin 4) ≠ 2) (k.injective he)
  · exact (by decide : (1 : Fin 4) ≠ 3) (k.injective he)

theorem oppositeDiagonal_iff_c4_free :
    OppositeDiagonal G ↔ (SimpleGraph.cycleGraph 4).Free G :=
  ⟨c4_free_of_oppositeDiagonal, oppositeDiagonal_of_c4_free⟩

end Finite713
