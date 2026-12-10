import FormalConjecturesUtil

/-! Embedding a bounded core over dense blocks, with reserves in the opposite blocks. -/

namespace Erdos713.ClusterLift

open Finset SimpleGraph Function

private theorem bad_rows_le {X : Type*} (S : Finset X) (g : X → ℕ) (r : ℕ)
    (h : ∑ x ∈ S, g x ≤ r ^ 2) : (S.filter (fun x ↦ r < g x)).card ≤ r := by
  classical
  let B := S.filter (fun x ↦ r < g x)
  have h₁ : B.card * (r+1) ≤ ∑ x ∈ B, g x := by
    calc
      B.card * (r+1) = ∑ _ ∈ B, (r+1) := by simp
      _ ≤ ∑ x ∈ B, g x := sum_le_sum fun x hx ↦ (mem_filter.mp hx).2
  have h₂ : ∑ x ∈ B, g x ≤ ∑ x ∈ S, g x :=
    sum_le_sum_of_subset (filter_subset ..)
  show B.card ≤ r
  by_contra! hn
  have hh := Nat.mul_le_mul_right (r+1) (show r+1 ≤ B.card from hn)
  nlinarith

/-- A finite graph embeds over dense prescribed blocks, even when several of its vertices
are assigned to the same block. All chosen vertices retain almost the whole opposite block
as possible neighbors, for every required edge. -/
theorem embed_core {V C Q : Type*} [Fintype C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : SimpleGraph C)
    (S : Q → Finset V) (lam : C → Q) (r : ℕ)
    (hsize : ∀ i, 2 * Fintype.card C * (r + 1) < (S (lam i)).card)
    (hdense : ∀ i j, R.Adj i j →
      ∑ v ∈ S (lam i), ((S (lam j)).filter (fun w ↦ ¬ G.Adj v w)).card ≤ r ^ 2) :
    ∃ f : C ↪ V, (∀ i, f i ∈ S (lam i)) ∧
      ∀ i j, R.Adj i j → G.Adj (f i) (f j) ∧
        ((S (lam j)).filter (fun w ↦ ¬ G.Adj (f i) w)).card ≤ r := by
  classical
  rcases isEmpty_or_nonempty C with hc | hc
  · exact ⟨Embedding.ofIsEmpty, isEmptyElim, isEmptyElim⟩
  let b : C := Classical.choice hc
  have hb := hsize b
  obtain ⟨u₀, -⟩ := nonempty_of_ne_empty (s := S (lam b)) (by intro hh; simp [hh] at hb)
  let M (v : V) (i : C) := (S (lam i)).filter (fun w ↦ ¬G.Adj v w)
  let D (i j : C) := if R.Adj i j then (S (lam i)).filter (fun v ↦ r < (M v j).card) else ∅
  have dBound (i j : C) : (D i j).card ≤ r := by
    dsimp [D]; split_ifs with hh
    · exact bad_rows_le _ _ r (hdense i j hh)
    · simp
  have aux (s : Finset C) : ∃ f : C → V, Set.InjOn f (↑s : Set C) ∧
      (∀ i ∈ s, f i ∈ S (lam i)) ∧
      (∀ i ∈ s, ∀ j, R.Adj i j → (M (f i) j).card ≤ r) ∧
      (∀ i ∈ s, ∀ j ∈ s, R.Adj i j → G.Adj (f i) (f j)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ u₀, by simp, by simp, by simp, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨f, hf, hmem, hM, hadj⟩ := ih
      let bad1 := univ.biUnion (D i)
      let missed (j : C) := if R.Adj j i then M (f j) i else ∅
      let bad2 := s.biUnion missed
      let forbidden := (bad1 ∪ bad2) ∪ s.image f
      have h₁ : bad1.card ≤ Fintype.card C * r := by
        calc
          _ ≤ ∑ j : C, (D i j).card := card_biUnion_le
          _ ≤ ∑ _ : C, r := sum_le_sum fun j _ ↦ dBound i j
          _ = _ := by simp
      have h₂ : bad2.card ≤ Fintype.card C * r := by
        calc
          _ ≤ ∑ j ∈ s, (missed j).card := card_biUnion_le
          _ ≤ ∑ _ ∈ s, r := by
            apply sum_le_sum; intro j hj; dsimp [missed]; split_ifs with hj'
            · exact hM j hj i hj'
            · simp
          _ ≤ _ := by simpa using Nat.mul_le_mul_right r s.card_le_univ
      have hfbd : forbidden.card < (S (lam i)).card := by
        have hnew := hsize i
        have h₃ := card_union_le (bad1 ∪ bad2) (s.image f)
        have h₄ := card_union_le bad1 bad2
        have h₅ := card_image_le (f := f) (s := s)
        exact lt_of_le_of_lt (by dsimp [forbidden]; nlinarith [s.card_le_univ]) hnew
      obtain ⟨v, hv, hfree⟩ : ∃ v ∈ S (lam i), v ∉ forbidden :=
        not_subset.mp <| fun h ↦ hfbd.not_ge <| card_le_card h
      have hvf : ∀ j ∈ s, v ≠ f j := by
        intro j hj he; apply hfree; apply mem_union_right; exact mem_image.mpr ⟨j,hj,he.symm⟩
      have hq (j : C) (hj : R.Adj i j) : (M v j).card ≤ r := by
        by_contra! h; apply hfree; apply mem_union_left; apply mem_union_left
        apply mem_biUnion.mpr; exact ⟨j, mem_univ _, by simp [D,hj,hv,h]⟩
      have hp (j : C) (hj : j ∈ s) (he : R.Adj i j) : G.Adj v (f j) := by
        by_contra h; apply hfree; apply mem_union_left; apply mem_union_right
        apply mem_biUnion.mpr; exact ⟨j, hj, by simpa [missed, he.symm, M, hv, G.adj_comm] using h⟩
      let g := update f i v
      have gig : g i = v := by simp [g]
      have gs {j : C} (hj : j ∈ s) : g j = f j := by
        simp [g, update_of_ne <| ne_of_mem_of_not_mem hj hi]
      refine ⟨g, ?_, ?_, ?_, ?_⟩
      · intro a ha b hb heq
        rcases mem_insert.mp ha with rfl | has <;> rcases mem_insert.mp hb with rfl | hbs
        · rfl
        · exact False.elim (hvf b hbs (by simpa [gig, gs hbs] using heq))
        · exact False.elim (hvf a has (by simpa [gig, gs has] using heq.symm))
        · exact hf has hbs (by simpa [gs has, gs hbs] using heq)
      · intro j hj; rcases mem_insert.mp hj with rfl | hj
        · simpa [gig] using hv
        · simpa [gs hj] using hmem j hj
      · intro j hj k hk; rcases mem_insert.mp hj with rfl | hj
        · simpa [gig] using hq k hk
        · simpa [gs hj] using hM j hj k hk
      · intro j hj k hk h
        rcases mem_insert.mp hj with rfl | hjs <;> rcases mem_insert.mp hk with rfl | hks
        · exact False.elim (h.ne rfl)
        · simpa [gig, gs hks] using hp k hks h
        · simpa [gs hjs, gig] using (hp j hjs h.symm).symm
        · simpa [gs hjs, gs hks] using hadj j hjs k hks h
  obtain ⟨f, h₁, h₂, h₃, h₄⟩ := aux univ
  exact ⟨⟨f, fun a b hab ↦ h₁ (mem_univ a) (mem_univ b) hab⟩,
    fun i ↦ h₂ i (mem_univ _), fun i j h ↦ ⟨h₄ i (mem_univ _) j (mem_univ _) h, h₃ i (mem_univ _) j h⟩⟩

/-- Numerical form for all fixed marked cores of size at most 1000, provided the
block-hole bound is at most `10⁻¹² d²`. The resulting marked endpoints can each see
at least `0.98 d` vertices of every prescribed opposite block. -/
theorem embed_core_98 {V C Q : Type*} [Fintype C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : SimpleGraph C)
    (S : Q → Finset V) (lam : C → Q) (d : ℕ)
    (hd : 1000000 ≤ d) (hC : Fintype.card C ≤ 1000)
    (hsize : ∀ i, 99*d ≤ 100*(S (lam i)).card)
    (hdense : ∀ i j, R.Adj i j → 1000000000000 *
      (∑ v ∈ S (lam i), ((S (lam j)).filter (fun w ↦ ¬ G.Adj v w)).card) ≤ d ^ 2) :
    ∃ f : C ↪ V, (∀ i, f i ∈ S (lam i)) ∧ ∀ i j, R.Adj i j →
      G.Adj (f i) (f j) ∧ 98*d ≤ 100*((S (lam j)).filter (G.Adj (f i))).card := by
  let r := d / 100000
  have hr : d ≤ 200000*r := by dsimp [r]; omega
  have hr' : 100000*r ≤ d := by dsimp [r]; omega
  have hsize' (i : C) : 2 * Fintype.card C * (r+1) < (S (lam i)).card := by
    have h := hsize i
    have hh := Nat.mul_le_mul_right (r+1) (Nat.mul_le_mul_left 2 hC)
    omega
  have hdense' (i j : C) (hij : R.Adj i j) :
      (∑ v ∈ S (lam i), ((S (lam j)).filter (fun w ↦ ¬ G.Adj v w)).card) ≤ r ^ 2 := by
    have h := hdense i j hij
    have hh : d * d ≤ (200000 * r) * (200000 * r) := Nat.mul_le_mul hr hr
    nlinarith
  obtain ⟨f, hmem, hf⟩ := embed_core G R S lam r hsize' hdense'
  refine ⟨f, hmem, fun i j hij ↦ ⟨(hf i j hij).1, ?_⟩⟩
  have h := (hf i j hij).2
  have h' := (S (lam j)).card_filter_add_card_filter_not (G.Adj (f i))
  have hs := hsize j
  omega

end Erdos713.ClusterLift
