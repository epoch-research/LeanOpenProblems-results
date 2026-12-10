import Submission.WordDefs

namespace ESCount

/-- The first symbol satisfying `P` uniquely determines the skipped block, child, and tail. -/
private theorem decode_block {V : Type*} (P : V → Prop) {b b' r r' : List V} {x x' : V}
    (hw : b ++ x :: r = b' ++ x' :: r')
    (hl : P x ∧ ∀ z ∈ b, ¬ P z) (hr : P x' ∧ ∀ z ∈ b', ¬ P z) :
    b = b' ∧ x = x' ∧ r = r' := by
  classical
  let isSkip (z : V) := decide (¬ P z)
  have prefix_eq {s t : List V} {v : V} (ok : P v ∧ ∀ z ∈ s, ¬ P z) :
      (s ++ v :: t).takeWhile isSkip = s := by
    have hall : ∀ z ∈ s, isSkip z := fun z hz => by simpa [isSkip] using ok.2 z hz
    have hstop : ¬ isSkip v := by simp [isSkip, ok.1]
    rw [List.takeWhile_append_of_pos hall, List.takeWhile_cons_of_neg hstop, List.append_nil]
  have hb := congrArg (List.takeWhile isSkip) hw
  rw [prefix_eq hl, prefix_eq hr] at hb
  exact ⟨hb, List.cons.inj (List.append_inj_right hw (congrArg List.length hb))⟩

/-- Agreement on the known labels lets us decode every instruction and the unused suffix. -/
private theorem decode_ordered {V : Type*} (G : SimpleGraph V) (p : ℕ → ℕ)
    (a a' : ℕ → V) (B B' : ℕ → List V) (U U' : List V)
    (known : List ℕ) (L : List (ℕ × ℕ)) (ho : Ordered p known L)
    (hk : ∀ i ∈ known, a i = a' i)
    (hl : ∀ t ∈ L, G.Adj (a (p t.1)) (a t.2) ∧ ∀ z ∈ B t.1, ¬ G.Adj (a (p t.1)) z)
    (hr : ∀ t ∈ L, G.Adj (a' (p t.1)) (a' t.2) ∧ ∀ z ∈ B' t.1, ¬ G.Adj (a' (p t.1)) z)
    (hw : body a B L ++ U = body a' B' L ++ U') :
    (∀ i ∈ L.map Prod.fst, B i = B' i) ∧ (∀ i ∈ L.map Prod.snd, a i = a' i) ∧ U = U' := by
  induction L generalizing known with
  | nil => exact ⟨by simp, by simp, by simpa [body] using hw⟩
  | cons t L ih =>
    obtain ⟨i, c⟩ := t
    have hp := hk _ ho.1
    have hword : B i ++ a c :: (body a B L ++ U) = B' i ++ a' c :: (body a' B' L ++ U') := by
      simpa [body, List.append_assoc] using hw
    obtain ⟨hb, hc, htail⟩ := decode_block (G.Adj (a (p i))) hword
      (hl _ List.mem_cons_self) (by rw [hp]; exact hr _ List.mem_cons_self)
    obtain ⟨hbs, hcs, hU⟩ := ih (c :: known) ho.2 (List.forall_mem_cons.mpr ⟨hc, hk⟩)
      (fun t ht => hl t (List.mem_cons_of_mem _ ht))
      (fun t ht => hr t (List.mem_cons_of_mem _ ht)) htail
    simp only [List.map_cons, List.forall_mem_cons]
    exact ⟨⟨hb, hbs⟩, ⟨hc, hcs⟩, hU⟩

/-- Decoding in schedule order recovers the natural-order word and the marked label. -/
theorem decode_stage {V : Type*} (G : SimpleGraph V) (p : ℕ → ℕ) (j : ℕ) (L : List (ℕ × ℕ))
    (ho : Ordered p [p j] L) (hids : (L.map Prod.fst).Perm (List.range' 1 j))
    (hvs : (p j :: L.map Prod.snd).Perm (List.range (j+1))) (a a' : ℕ → V)
    (B B' : ℕ → List V) (U U' : List V)
    (hgood : ∀ t ∈ L, G.Adj (a (p t.1)) (a t.2))
    (hgood' : ∀ t ∈ L, G.Adj (a' (p t.1)) (a' t.2))
    (hmiss : ∀ t ∈ L, ∀ z ∈ B t.1, ¬ G.Adj (a (p t.1)) z)
    (hmiss' : ∀ t ∈ L, ∀ z ∈ B' t.1, ¬ G.Adj (a' (p t.1)) z)
    (heq : a (p j) :: (body a B L ++ U) = a' (p j) :: (body a' B' L ++ U')) :
    (a 0 :: (body a B (orig j) ++ U) = a' 0 :: (body a' B' (orig j) ++ U')) ∧ a j = a' j := by
  obtain ⟨hroot, htail⟩ := List.cons.inj heq
  obtain ⟨hB, hv, hU⟩ := decode_ordered G p a a' B B' U U' [p j] L ho (by simpa using hroot)
    (fun t ht => ⟨hgood t ht, hmiss t ht⟩) (fun t ht => ⟨hgood' t ht, hmiss' t ht⟩) htail
  have ha (i : ℕ) (hi : i ≤ j) : a i = a' i := by
    have hmem := hvs.mem_iff.mpr (List.mem_range.mpr (Nat.lt_succ_of_le hi))
    rcases List.mem_cons.mp hmem with rfl | h
    · exact hroot
    · exact hv i h
  have hbody : body a B (orig j) = body a' B' (orig j) := by
    apply List.flatMap_congr
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    have hbound := (List.mem_range'_1.mp hi).2
    change B i ++ [a i] = B' i ++ [a' i]
    rw [hB i (hids.mem_iff.mpr hi), ha i (by omega)]
  exact ⟨by rw [ha 0 (Nat.zero_le _), hbody, hU], ha j le_rfl⟩

end ESCount
