import Submission.API

/-! # Routing from a rich pair of vertex sets

The greedy choices are made in the host, not in disjoint copies of the two
sets. A single forbidden set covers both roles, all the way down to the
selection of the links.
-/

namespace TuranReal
open Finset Vec

namespace RichRouting

variable {I K V : Type}

/-- Choose a block of `K` private vertices for each `i`. The local construction
only has to handle a forbidden set; it need not know about the other blocks. -/
private theorem chooseRows [Fintype I] [Fintype K] [Nonempty V]
    (P : I → (K → V) → Prop) (S : Finset V) (M : ℕ)
    (budget : S.card + Fintype.card I * Fintype.card K < M)
    (pick : ∀ i (T : Finset V), T.card < M →
      ∃ b : K ↪ V, P i b ∧ ∀ k, b k ∉ T) :
    ∃ f : (I × K) ↪ V, (∀ i, P i (fun k => f (i,k))) ∧ ∀ p, f p ∉ S := by
  classical
  have aux (s : Finset I) : ∃ f : I → K → V,
      (∀ i ∈ s, P i (f i)) ∧ (∀ i ∈ s, ∀ k, f i k ∉ S) ∧
      ∀ i ∈ s, ∀ l ∈ s, ∀ k t, f i k = f l t → i = l ∧ k = t := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ _ => Classical.arbitrary V, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨f, hP, hS, hinj⟩ := ih
      let U := (s ×ˢ (univ : Finset K)).image (fun p => f p.1 p.2)
      let T := S ∪ U
      have hU : U.card ≤ Fintype.card I * Fintype.card K := calc
        _ ≤ (s ×ˢ (univ : Finset K)).card := card_image_le
        _ = s.card * Fintype.card K := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ s.card_le_univ
      have hT : T.card < M := (card_union_le S U).trans_lt (by omega)
      obtain ⟨b, hb, havoid⟩ := pick i T hT
      have hne (l : I) (hl : l ∈ s) (k t : K) : b k ≠ f l t := by
        intro eq
        apply havoid k
        exact mem_union_right _ (mem_image.mpr ⟨(l,t), mem_product.mpr ⟨hl, mem_univ t⟩, eq.symm⟩)
      let g (l : I) := if l = i then (b : K → V) else f l
      refine ⟨g, ?_, ?_, ?_⟩
      · intro l hl
        rcases mem_insert.mp hl with rfl | hl
        · simpa [g] using hb
        · simpa [g, ne_of_mem_of_not_mem hl hi] using hP l hl
      · intro l hl k
        rcases mem_insert.mp hl with rfl | hl
        · simpa [g] using (fun h => havoid k (mem_union_left U h) : b k ∉ S)
        · simpa [g, ne_of_mem_of_not_mem hl hi] using hS l hl k
      · intro l hl l' hl' k t eq
        by_cases hl₀ : l = i <;> by_cases hl₁ : l' = i
        · exact ⟨hl₀.trans hl₁.symm, b.injective (by simpa [g, hl₀, hl₁] using eq)⟩
        · have hm := (mem_insert.mp hl').resolve_left hl₁
          exact (hne _ hm k t (by simpa [g, hl₀, hl₁] using eq)).elim
        · have hm := (mem_insert.mp hl).resolve_left hl₀
          exact (hne _ hm t k (by simpa [g, hl₀, hl₁] using eq.symm)).elim
        · exact hinj _ ((mem_insert.mp hl).resolve_left hl₀) _ ((mem_insert.mp hl').resolve_left hl₁)
            k t (by simpa [g, hl₀, hl₁] using eq)
  obtain ⟨f,hP,hS,hinj⟩ := aux univ
  let emb : (I × K) ↪ V := ⟨fun p => f p.1 p.2, by
    rintro ⟨i,k⟩ ⟨l,t⟩ eq
    obtain ⟨rfl,rfl⟩ := hinj i (mem_univ i) l (mem_univ l) k t eq
    rfl⟩
  exact ⟨emb, fun i => hP i (mem_univ i), fun p => hS p.1 (mem_univ _) p.2⟩

/-- The one-vertex block case, for growing a whole layer of the forest. -/
private theorem chooseNeighbors [Fintype I] [Nonempty V] (C : I → Finset V)
    (S : Finset V) (M : ℕ) (budget : S.card + Fintype.card I < M)
    (deg : ∀ i, M ≤ (C i).card) :
    ∃ b : I ↪ V, (∀ i, b i ∈ C i) ∧ ∀ i, b i ∉ S := by
  classical
  obtain ⟨f, hf, hs⟩ := chooseRows (K := Unit) (fun i r => r () ∈ C i) S M
    (by simpa using budget) (by
      intro i T hT
      obtain ⟨v, hv, hn⟩ := exists_mem_notMem_of_card_lt_card (hT.trans_le (deg i))
      exact ⟨⟨fun _ => v, fun _ _ _ => Subsingleton.elim ..⟩, hv, fun _ => hn⟩)
  exact ⟨⟨fun i => f (i,()), fun _ _ eq => congrArg Prod.fst (f.injective eq)⟩,
    hf, fun i => hs (i,())⟩

/-- Evaluation with `h` internal positions, using the same numbering as `thread`. -/
private def point {h : ℕ} (x y : V) (r : Fin h → V) (i : ℕ) : V :=
  if i = 0 then x else if hi : i-1 < h then r ⟨i-1,hi⟩ else y

private def Joins {h : ℕ} (G : SimpleGraph V) (x y : V) (r : Fin h → V) : Prop :=
  ∀ i ≤ h, G.Adj (point x y r i) (point x y r (i+1))

private def snoc {h : ℕ} (r : Fin h → V) (z : V) (k : Fin (h+1)) : V :=
  if hk : k.val < h then r ⟨k.val,hk⟩ else z

private theorem joins_snoc {h : ℕ} {G : SimpleGraph V} {x y z : V} {r : Fin h → V}
    (hom : Joins G x z r) (adj : G.Adj z y) : Joins G x y (snoc r z) := by
  have compat (i : ℕ) (hi : i ≤ h+1) : point x y (snoc r z) i = point x z r i := by
    by_cases h0 : i = 0
    · simp [point, h0]
    · simp [point, h0, show i-1 < h+1 by omega, snoc]
  intro i hi
  by_cases h' : i ≤ h
  · rw [compat _ (by omega), compat _ (by omega)]
    exact hom i h'
  · obtain rfl : i = h+1 := by omega
    simpa [point, snoc] using adj

/-- Appending a fresh layer preserves injectivity on *all* edge/position pairs. -/
private def snocEmbedding {h : ℕ} (r : (I × Fin h) ↪ V) (z : I ↪ V)
    (sep : ∀ p i, r p ≠ z i) : (I × Fin (h+1)) ↪ V where
  toFun p := snoc (fun k => r (p.1,k)) (z p.1) p.2
  inj' := by
    rintro ⟨i,k⟩ ⟨l,t⟩ eq
    by_cases hk : k.val < h <;> by_cases ht : t.val < h
    · have eq' := r.injective (show r (i,⟨k.val,hk⟩) = r (l,⟨t.val,ht⟩) by
          simpa [snoc, hk, ht] using eq)
      have h₁ : i = l := congrArg Prod.fst eq'
      have h₂ : k.val = t.val := congrArg (fun p : I × Fin h => p.2.val) eq'
      exact Prod.ext h₁ (Fin.ext h₂)
    · exact (sep (i,⟨k.val,hk⟩) l (by simpa [snoc, hk, ht] using eq)).elim
    · exact (sep (l,⟨t.val,ht⟩) i (by simpa [snoc, hk, ht] using eq.symm)).elim
    · exact Prod.ext (z.injective (by simpa [snoc, hk, ht] using eq)) (Fin.ext (show k.val = t.val by omega))

/-- Grow one private neighbor per edge in each layer, starting at the
(destination) ends `b`. At depth zero all tips are in `P 0`, so the block
picker can fill the remaining `a` interior positions simultaneously. -/
private theorem growTails [Fintype I] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M a : ℕ)
    (P : ℕ → Finset V)
    (step : ∀ n v, v ∈ P (n+1) → M ≤ ((P n).filter (G.Adj v)).card)
    (x : I → V)
    (pick : ∀ i y, y ∈ P 0 → ∀ T : Finset V, T.card < M →
      ∃ r : Fin a ↪ V, Joins G (x i) y r ∧ ∀ k, r k ∉ T)
    (n : ℕ) (b : I → V) (hb : ∀ i, b i ∈ P n) (S : Finset V)
    (budget : S.card + Fintype.card I * (a+n) < M) :
    ∃ r : (I × Fin (a+n)) ↪ V, (∀ i, Joins G (x i) (b i) (fun k => r (i,k))) ∧
      ∀ p, r p ∉ S := by
  classical
  induction n generalizing b S with
  | zero =>
    exact chooseRows _ S M (by simpa using budget) (fun i => pick i _ (hb i))
  | succ n ih =>
    change S.card + Fintype.card I * ((a+n)+1) < M at budget
    rw [Nat.mul_succ] at budget
    obtain ⟨z, hz, hzS⟩ := chooseNeighbors (fun i => (P n).filter (G.Adj (b i))) S M
      (by omega) (fun i => step n _ (hb i))
    let T := S ∪ univ.map z
    have hcard : T.card ≤ S.card + Fintype.card I := by simpa [T] using card_union_le S (univ.map z)
    have hzT (i : I) : z i ∈ T := mem_union_right _ (mem_map_of_mem z (mem_univ i))
    obtain ⟨r, hr, hrT⟩ := ih z (fun i => (mem_filter.mp (hz i)).1) T (by omega)
    let r' := snocEmbedding r z (fun p i eq => hrT p (eq ▸ hzT i))
    refine ⟨r', fun i => joins_snoc (hr i) (mem_filter.mp (hz i)).2.symm, ?_⟩
    rintro ⟨i,k⟩
    change snoc (fun t => r (i,t)) (z i) k ∉ S
    by_cases hk : k.val < a+n
    · simp only [snoc, dif_pos hk]
      exact fun hp => hrT _ (mem_union_left _ hp)
    · simpa [snoc, hk] using hzS i

/-- Alternate roles by distance from a tip. No disjointness of `Y` and `Z`
is required. -/
private def layer (Y Z : Finset V) (n : ℕ) := if n % 2 = 0 then Y else Z

private theorem layer_step {G : SimpleGraph V} [DecidableRel G.Adj] {M : ℕ} {Y Z : Finset V}
    (dy : ∀ y ∈ Y, M ≤ (Z.filter (G.Adj y)).card)
    (dz : ∀ z ∈ Z, M ≤ (Y.filter (G.Adj z)).card)
    (n : ℕ) (v : V) (hv : v ∈ layer Y Z (n+1)) :
    M ≤ ((layer Y Z n).filter (G.Adj v)).card := by
  by_cases hn : n % 2 = 0
  · simpa [layer, hn] using dz v (by simpa [layer, show (n+1)%2 ≠ 0 by omega] using hv)
  · simpa [layer, hn] using dy v (by simpa [layer, show (n+1)%2 = 0 by omega] using hv)

private def withPole (w : V) (x : I ↪ V) (sep : ∀ i, w ≠ x i) : Option I ↪ V where
  toFun
    | none => w
    | some i => x i
  inj' := by
    rintro (_|i) (_|k) eq
    · rfl
    · exact (sep k eq).elim
    · exact (sep i eq.symm).elim
    · exact congrArg some (x.injective eq)

private def twoRows (p q : I ↪ V) (sep : ∀ i k, p i ≠ q k) : (Bool × I) ↪ V where
  toFun
    | (false, i) => p i
    | (true, i) => q i
  inj' := by
    rintro ⟨(_|_),i⟩ ⟨(_|_),k⟩ eq
    · exact Prod.ext rfl (p.injective eq)
    · exact (sep i k eq).elim
    · exact (sep k i eq.symm).elim
    · exact Prod.ext rfl (q.injective eq)

/-- Each pole gets a full row of old vertices (some are dummies). Reserve the
*entire* false row before choosing even the true pole. -/
private theorem chooseAnchors [Fintype I] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : ℕ}
    (w : V) (x : I ↪ V) (wx : ∀ i, G.Adj w (x i))
    (P Q : Finset V) (hP : M ≤ P.card)
    (deg : ∀ u ∈ P, M ≤ (Q.filter (G.Adj u)).card) (budget : 2 * (Fintype.card I + 1) < M) :
    ∃ A : (Bool × Option I) ↪ V, A (false,none) = w ∧
      (∀ i, A (false,some i) = x i) ∧ (∀ i, A (true,some i) ∈ Q) ∧
      ∀ s i, G.Adj (A (s,none)) (A (s,some i)) := by
  classical
  let p := withPole w x (fun i => (wx i).ne)
  let R := univ.map p
  have hR : R.card = Fintype.card I + 1 := by simp [R]
  obtain ⟨u, hu, hur⟩ := exists_mem_notMem_of_card_lt_card (show R.card < P.card by omega)
  have hS := card_insert_le u R
  obtain ⟨b, hb, hbS⟩ := chooseNeighbors (fun _ : I => Q.filter (G.Adj u)) (insert u R) M
    (by omega) (fun _ => deg u hu)
  let q := withPole u b (fun i => (mem_filter.mp (hb i)).2.ne)
  have hq : ∀ o, q o ∉ R := by
    rintro (_|i)
    · exact hur
    · exact fun hm => hbS i (mem_insert_of_mem hm)
  let A := twoRows p q (fun i k eq => hq k (eq ▸ mem_map_of_mem p (mem_univ i)))
  refine ⟨A, rfl, fun _ => rfl, fun i => (mem_filter.mp (hb i)).1, ?_⟩
  rintro (_|_) i
  · exact wx i
  · exact (mem_filter.mp (hb i)).2

/-- Restrict a simple link of length `a+1` to its `a` internal positions. -/
private theorem rowOfLink {a : ℕ} {G : SimpleGraph V} {x y : V} {T : Finset V}
    (link : Link G (a+1) x y T) :
    ∃ r : Fin a ↪ V, Joins G x y r ∧ ∀ k, r k ∉ T := by
  obtain ⟨p, inj, walk, hx, hy, avoid⟩ := link
  let ix (k : Fin a) : Fin ((a+1)+1) := ⟨k.val+1, by omega⟩
  let r : Fin a ↪ V := ⟨fun k => p (ix k), by
    intro k t eq
    have hk := congrArg Fin.val (inj eq)
    apply Fin.ext
    dsimp [ix] at hk
    omega⟩
  have rval (k : Fin a) : r k = atN p (k.val+1) := (atN_val p (ix k)).symm
  have eval (i : ℕ) (hi : i ≤ a+1) : point x y r i = atN p i := by
    by_cases h₀ : i = 0
    · simpa [point, h₀] using hx.symm
    · by_cases h₁ : i-1 < a
      · simp [point, h₀, h₁, rval, show i-1+1 = i by omega]
      · obtain rfl : i = a+1 := by omega
        simpa [point] using hy.symm
  refine ⟨r, ?_, ?_⟩
  · intro i hi
    rw [eval _ (by omega), eval _ (by omega)]
    exact walk i (by omega)
  · intro k
    rw [rval]
    exact avoid _ (by omega) (by omega)

/-- Forget the dummy old vertices, retaining only the row matching `F.side`. -/
private def labels (F : Shape) (h : ℕ) : PoleV F h ↪ (Bool × Option F.V) ⊕ (F.E × Fin h) where
  toFun
    | .inl s => .inl (s, none)
    | .inr (.inl v) => .inl (F.side v, some v)
    | .inr (.inr p) => .inr p
  inj' := by
    rintro (s|v|p) (s'|v'|p') eq <;> simp_all

end RichRouting

open RichRouting in
/-- Richness supplies a copy of the two-pole graph with `h` private interior
vertices per thread. The forbidden-set budget includes even the unused copies
of the old vertices in the two rows. -/
theorem rich_routes (F : Shape) (h j : ℕ) (hj : 2 ≤ j) (hjh : j ≤ h+1) :
    ∃ M : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Rich F G j M → Routes F h G := by
  classical
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ h by omega)
  -- `a` positions come from each link, `d` from its private tail.
  let M := 2 * (Fintype.card F.V + 1) + Fintype.card F.E * (a+d) + 1
  refine ⟨M, ?_⟩
  intro V _ G
  rintro ⟨w, x, Y, Z, hY, hZ, wx, dy, dz, links⟩
  have : Nonempty V := ⟨w⟩
  let P := layer Y Z
  have step : ∀ n v, v ∈ P (n+1) → M ≤ ((P n).filter (G.Adj v)).card := layer_step dy dz
  have large : M ≤ (P (d+1)).card := by
    have ne : (P (d+1+1)).Nonempty := by unfold P layer; split <;> assumption
    obtain ⟨v,hv⟩ := ne
    exact (step (d+1) v hv).trans (card_filter_le ..)
  obtain ⟨A, _, hAx, hAP, star⟩ := chooseAnchors w x wx (P (d+1)) (P d) large (step d)
    (by dsimp [M]; omega)
  let S := univ.map A
  have budget : S.card + Fintype.card F.E * (a+d) < M := by simp [S, M]
  obtain ⟨r, hom, fresh⟩ := growTails G M a P step (fun e => x (F.src e)) (by
    intro e y hy T hT
    exact rowOfLink (links (F.src e) y (by simpa [P, layer] using hy) T hT.le))
    d (fun e => A (true,some (F.dst e))) (fun e => hAP (F.dst e)) S budget
  let host : ((Bool × Option F.V) ⊕ (F.E × Fin (a+d))) ↪ V :=
    ⟨Sum.elim A r, A.injective.sumElim r.injective
      (fun o p eq => fresh p (eq ▸ mem_map_of_mem A (mem_univ o)))⟩
  let f := (labels F (a+d)).trans host
  refine ⟨f, fun v => star (F.side v) v, ?_⟩
  have eval (e : F.E) (i : ℕ) : f (thread F (a+d) e i) =
      point (x (F.src e)) (A (true,some (F.dst e))) (fun k => r (e,k)) i := by
    unfold thread point
    split_ifs
    · change A (F.side (F.src e),some (F.src e)) = x (F.src e)
      rw [F.src_side, hAx]
    · rfl
    · change A (F.side (F.dst e),some (F.dst e)) = A (true,some (F.dst e))
      rw [F.dst_side]
  intro e i hi
  rw [eval, eval]
  exact hom e i hi

end TuranReal
