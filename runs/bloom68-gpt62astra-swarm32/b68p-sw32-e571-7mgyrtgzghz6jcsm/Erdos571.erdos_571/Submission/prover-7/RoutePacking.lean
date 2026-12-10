import Mathlib

namespace Erdos571.Packing
open Finset

/-- A finite set with at most `K` (reflexive, symmetric) conflicts per point
contains a pairwise conflict-free subfamily of relative size `≥ 1/K`. -/
theorem greedy {I : Type*} (s : Finset I) (K : ℕ) (r : I → I → Prop)
    (hsymm : Symmetric r) [∀ x, DecidablePred (r x)]
    (href : ∀ x ∈ s, r x x)
    (hc : ∀ x ∈ s, (s.filter (r x)).card ≤ K) :
    ∃ q : Finset I, q ⊆ s ∧ s.card ≤ K * q.card ∧
      (q : Set I).Pairwise (fun a b => ¬r a b) := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  next =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨∅, by simp, by simp, by simp⟩
    · let b := s.filter (r x)
      have hbs : b ⊆ s := filter_subset ..
      have hxb : x ∈ b := mem_filter.mpr ⟨hx, href x hx⟩
      have hlt := sdiff_ssubset hbs ⟨x, hxb⟩
      obtain ⟨q, hq, hsz, hgood⟩ := ih (s \ b) hlt
        (fun y hy => href y (mem_sdiff.mp hy).1) (fun y hy =>
          (card_le_card <| filter_subset_filter _ sdiff_subset).trans (hc y (mem_sdiff.mp hy).1))
      have hxq : x ∉ q := fun h => (mem_sdiff.mp (hq h)).2 hxb
      refine ⟨insert x q, insert_subset hx (hq.trans sdiff_subset), ?_, ?_⟩
      · rw [card_insert_of_notMem hxq, Nat.mul_succ]
        calc _ = (s \ b).card + b.card := (card_sdiff_add_card_eq_card hbs).symm
             _ ≤ _ := Nat.add_le_add hsz (hc x hx)
      · have hs : ∀ y ∈ q, ¬r x y := by
          intro y hy hxy
          exact (mem_sdiff.mp (hq hy)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (hq hy)).1, hxy⟩)
        intro i hi j hj hij
        change i ∈ insert x q at hi
        change j ∈ insert x q at hj
        by_cases hix : i = x
        · subst i
          exact hs _ (mem_of_mem_insert_of_ne hj hij.symm)
        · have hiq := mem_of_mem_insert_of_ne hi hix
          by_cases hjx : j = x
          · subst j
            exact fun h => hs _ hiq (hsymm h)
          · exact hgood hiq (mem_of_mem_insert_of_ne hj hjx) hij

/-- A random coloring agrees with prescribed colors on at most `l` positions
on a `q^(-l)` fraction of a family, for some coloring. -/
theorem partize {I V : Type*} [Fintype V] (s : Finset I) (l q : ℕ)
    (hq : 0 < q) (dom : I → Finset V) (val : I → V → Fin q)
    (hd : ∀ i ∈ s, (dom i).card ≤ l) :
    ∃ c : V → Fin q, s.card ≤ q^l *
      (s.filter (fun i => ∀ v ∈ dom i, c v = val i v)).card := by
  classical
  let T := (univ : Finset (V → Fin q))
  let good (i : I) (c : V → Fin q) := ∀ v ∈ dom i, c v = val i v
  let N := Fintype.card V
  have count (i : I) : (T.filter (good i)).card = q ^ (N - (dom i).card) := by
    let choices (v : V) : Finset (Fin q) := if v ∈ dom i then {val i v} else univ
    have he : T.filter (good i) = Fintype.piFinset choices := by
      ext c
      simp [T, good, Fintype.mem_piFinset, choices]
      constructor
      · intro h v
        by_cases hv : v ∈ dom i <;> simp_all
      · intro h v hv
        simpa [hv] using h v
    rw [he, Fintype.card_piFinset]
    have hprod : ∀ v, (choices v).card = if v ∈ dom i then 1 else q := by
      intro v
      by_cases hv : v ∈ dom i <;> simp [choices, hv]
    simp_rw [hprod]
    rw [prod_ite]
    simp [filter_notMem_eq_sdiff, N, card_sdiff_of_subset]
  have hinv : ∃ c ∈ T, ∀ a ∈ T, (s.filter (good · a)).card ≤ (s.filter (good · c)).card := by
    haveI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    exact exists_max_image _ _ (by simpa [T] using (univ_nonempty : (univ : Finset (V → Fin q)).Nonempty))
  obtain ⟨c, _, hc⟩ := hinv
  refine ⟨c, ?_⟩
  suffices H : s.card ≤ q ^ l * (s.filter (good · c)).card from by
    convert! H using 3
    ext i; simp [good]
  have hcard : T.card = q ^ N := by simp [T,N]
  have hpow (i : I) (hi : i ∈ s) : q ^ N ≤ q ^ l * (T.filter (good i)).card := by
    rw [count, ← pow_add]
    exact Nat.pow_le_pow_right hq (by have ha := hd i hi; omega)
  have hdouble := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := s) (t := T) good
  simp only [bipartiteAbove, bipartiteBelow] at hdouble
  have hh := calc
    s.card * q ^ N = ∑ _i ∈ s, q ^ N := by simp
    _ ≤ ∑ i ∈ s, q ^ l * (T.filter (good i)).card := sum_le_sum hpow
    _ = q ^ l * (∑ a ∈ T, (s.filter (good · a)).card) := by rw [← mul_sum, hdouble]
    _ ≤ q ^ l * (∑ _a ∈ T, (s.filter (good · c)).card) := Nat.mul_le_mul_left _ (sum_le_sum hc)
    _ = q ^ N * (q ^ l * (s.filter (good · c)).card) := by simp [hcard]; ring
  rw [Nat.mul_comm] at hh
  exact Nat.le_of_mul_le_mul_left hh (pow_pos hq _)

open scoped Classical in
/-- Pack a set of labelled routes into oriented edges of a bipartite simple
shadow, whose realizing interiors are pairwise disjoint and disjoint from all
chosen endpoints. Assumes bounded multiplicities of endpoint pairs and
internal vertices (the light-subpath bounds). -/
theorem pack {I V : Type*} [Fintype V] (s : Finset I)
    (L R : I → V) (mid : I → Finset V) (k M B : ℕ)
    (hd : ∀ i ∈ s, (mid i).card ≤ k)
    (hn : ∀ i ∈ s, L i ≠ R i ∧ L i ∉ mid i ∧ R i ∉ mid i)
    (hM : ∀ x y : V, (s.filter (fun p => L p = x ∧ R p = y)).card ≤ M)
    (hB : ∀ v : V, (s.filter (fun p => v ∈ mid p)).card ≤ B) :
    ∃ t ⊆ s, ∃ c : V → Fin 3,
      s.card ≤ 3 ^ (k + 2) * (M + k * B) * t.card ∧
      (∀ p ∈ t, c (L p) = 0 ∧ c (R p) = 1 ∧ ∀ v ∈ mid p, c v = 2) ∧
      (t : Set I).InjOn (fun p => (L p, R p)) ∧
      (t : Set I).Pairwise (fun p q => Disjoint (mid p) (mid q)) := by
  classical
  let dom i := insert (L i) (insert (R i) (mid i))
  let colors (i : I) (v : V) : Fin 3 := if v = L i then 0 else if v = R i then 1 else 2
  obtain ⟨c, h⟩ := partize s (k+2) 3 (by decide) dom colors fun i hi => by
    have h₁ := card_insert_le (L i) (insert (R i) (mid i))
    have h₂ := card_insert_le (R i) (mid i)
    have := hd i hi
    dsimp [dom]
    omega
  let s' := s.filter (fun i => ∀ v ∈ dom i, c v = colors i v)
  have h' : s.card ≤ 3^(k+2) * s'.card := by convert! h using 3; ext i; simp [s']
  have hs' : s' ⊆ s := filter_subset ..
  let conf (p q : I) := (L q = L p ∧ R q = R p) ∨ ¬ Disjoint (mid p) (mid q)
  have hconf : ∀ p ∈ s', (s'.filter (conf p)).card ≤ M + k*B := by
    intro p hp
    let fib := s.filter (fun q => L q = L p ∧ R q = R p)
    let hit (v : V) := s.filter (fun q => v ∈ mid q)
    have sub : s'.filter (conf p) ⊆ fib ∪ (mid p).biUnion hit := by
      intro q hq
      obtain ⟨hq', he | he⟩ := mem_filter.mp hq
      · exact mem_union_left _ (mem_filter.mpr ⟨hs' hq', he⟩)
      · obtain ⟨v, hv, hqv⟩ := not_disjoint_iff.mp he
        exact mem_union_right _ (mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨hs' hq', hqv⟩⟩)
    calc _ ≤ _ := card_le_card sub
         _ ≤ _ := card_union_le ..
         _ ≤ M + (∑ v ∈ mid p, (hit v).card) := Nat.add_le_add (hM ..) card_biUnion_le
         _ ≤ M + ∑ _v ∈ mid p, B := Nat.add_le_add_left (sum_le_sum (fun i _ => hB i)) _
         _ ≤ _ := by simpa using Nat.add_le_add_left (Nat.mul_le_mul_right B (hd p (hs' hp))) M
  obtain ⟨t, ht, hsize, hgood⟩ := greedy s' _ conf (fun a b => by
    simp only [conf, eq_comm, disjoint_comm (a := mid a) (b := mid b)]
    aesop) (fun p _ => Or.inl ⟨rfl,rfl⟩) hconf
  refine ⟨t, ht.trans hs', c, ?_, ?_, ?_, ?_⟩
  · rw [Nat.mul_assoc]
    exact h'.trans (Nat.mul_le_mul_left _ hsize)
  · intro p hp
    obtain ⟨hp₀, hc⟩ := mem_filter.mp (ht hp)
    obtain ⟨hlr, hLm, hRm⟩ := hn p hp₀
    refine ⟨?_, ?_, ?_⟩
    · simpa [colors] using hc (L p) (by simp [dom])
    · simpa [colors, Ne.symm hlr] using hc (R p) (by simp [dom])
    · intro v hv
      have hvl : v ≠ L p := fun e => hLm (e ▸ hv)
      have hvr : v ≠ R p := fun e => hRm (e ▸ hv)
      simpa [colors,hvl,hvr] using hc v (by simp [dom,hv])
  · intro a ha b hb hab
    by_contra hn
    exact hgood ha hb hn (Or.inl ⟨(congrArg Prod.fst hab).symm, (congrArg Prod.snd hab).symm⟩)
  · intro a ha b hb hn
    by_contra hd
    exact hgood ha hb hn (Or.inr hd)

end Erdos571.Packing
