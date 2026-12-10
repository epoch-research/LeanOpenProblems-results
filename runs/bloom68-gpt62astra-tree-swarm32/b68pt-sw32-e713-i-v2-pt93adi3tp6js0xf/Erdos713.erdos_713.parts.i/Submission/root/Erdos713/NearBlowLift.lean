import Submission.Erdos713.HubTemplate

/-! # Lifting the hub graph from approximate clone classes -/

/- # A bounded palette for the hub-and-book graph -/

namespace E713.Pattern

abbrev Slot (F : E713.Pattern) (k : ℕ) := F.Role ⊕ Book F k
abbrev Bag (F : E713.Pattern) (k : ℕ) := Slot F k ⊕ Slot F k

variable {F : E713.Pattern} {k t : ℕ}

def owner : Book F k → F.Role
  | .role r => r
  | .tester e _ _ => .inr (F.right e)

def coreSlot : Core F k → Slot F k
  | .role r => .inl r
  | .mate r => .inr (.role r)
  | .atCell e j (.wing s) => .inr (.tester e j s)
  | .atCell e _ .value | .atCell e _ .center => .inl (.inr (F.right e))

def bagOf (pay : Book F k → ℕ) : Vertex F k t → Bag F k
  | .core c => .inl (coreSlot c)
  | .ear b i flag =>
    if i.val < pay b then
      if flag then .inl (.inl (owner b)) else .inr (.inl (owner b))
    else
      if flag then .inr (.inr b) else .inl (.inr b)

@[simp] theorem coreSlot_left (b : Book F k) : coreSlot b.left = .inl (owner b) := by
  cases b <;> rfl
@[simp] theorem coreSlot_right (b : Book F k) : coreSlot b.right = .inr b := by
  cases b <;> rfl
@[simp] theorem coreSlot_prev (e : F.IEdge) (j : Fin k) :
    coreSlot (.prev e j) = .inl (.inr (F.right e)) := by
  unfold Core.prev; split <;> rfl
@[simp] theorem coreSlot_last (e : F.IEdge) :
    coreSlot (.last k e) = .inl (.inr (F.right e)) := by
  unfold Core.last; split <;> rfl

/-- Any realization of the role edges, together with fresh private neighboring bags,
respects every edge of the hub graph, regardless of how each book pays for its ears. -/
theorem bagOf_adj {V : Type*} (Q : SimpleGraph V) (g : Bag F k → V) (pay : Book F k → ℕ)
    (hcross : ∀ e, Q.Adj (g (.inl (.inl (.inl (F.left e)))))
      (g (.inl (.inl (.inr (F.right e))))))
    (hbook : ∀ b : Book F k, Q.Adj (g (.inl (.inl (owner b)))) (g (.inl (.inr b))))
    (hres : ∀ s, Q.Adj (g (.inl s)) (g (.inr s)))
    {x y : Vertex F k t} (hxy : (F.graph k t).Adj x y) :
    Q.Adj (g (bagOf pay x)) (g (bagOf pay y)) := by
  have ha {v w : Vertex F k t} (a : Arc F k t v w) :
      Q.Adj (g (bagOf pay v)) (g (bagOf pay w)) := by
    cases a with
    | book b => simpa [bagOf] using hbook b
    | earL b i =>
      by_cases h : i.val < pay b
      · simpa [bagOf,h] using hres (.inl (owner b))
      · simpa [bagOf,h] using hbook b
    | earM b i =>
      by_cases h : i.val < pay b
      · simpa [bagOf,h] using (hres (.inl (owner b))).symm
      · simpa [bagOf,h] using hres (.inr b)
    | earR b i =>
      by_cases h : i.val < pay b
      · simpa [bagOf,h] using hbook b
      · simpa [bagOf,h] using (hres (.inr b)).symm
    | oldWing e j s => simp only [bagOf,coreSlot_prev]; exact hbook (.tester e j s)
    | newWing e j s => exact hbook (.tester e j s)
    | cross e => simp only [bagOf,coreSlot_last]; exact (hcross e).symm
  rw [graph, SimpleGraph.fromRel_adj] at hxy
  rcases hxy.2 with a | a
  · exact ha a
  · exact (ha a).symm

end E713.Pattern

/- # Uniform slack for splitting the ears between their two anchor classes -/

namespace E713.Pattern

/-- For any fixed number of books, old vertices and forbidden neighbors, one ratio
of class defect to clone capacity suffices for all large capacities. `p` is the
number of controller ears paid by the controller, and `q` is the ordinary tester's
contribution to the shared class. The private classes pay all remaining ears. -/
theorem hubBudget (n c d b : ℕ) :
    ∃ K > b, ∀ t ≥ K, let m := t/K
      ∃ (p q r : ℕ), 0 < m ∧ p + n*q ≤ r ∧ (8*t)/5+1-p ≤ r ∧ t+1-q ≤ r ∧
        c + r + (d+b+1)*m < t := by
  let a := c+d+b+3
  let K := 100*(n+1)*(a+2)
  have hK : b < K := by dsimp [K,a]; nlinarith
  refine ⟨K,hK,?_⟩
  intro t ht
  let m := t/K
  have hmp : 1 ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr (by simpa using ht)
  have hk : 100*((n+1)*(a+2)*m) ≤ t := by
    simpa [m, K, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_div_le t K
  have hbudget : n*(a*m+1)+a*m ≤ (n+1)*(a+2)*m := by
    nlinarith [Nat.mul_le_mul_left n hmp]
  have hsmall : 100*(n*(a*m+1)+a*m) ≤ t :=
    (Nat.mul_le_mul_left 100 hbudget).trans hk
  have ham : a*m ≤ t := by omega
  have ha1 : 0 < a := by dsimp [a]; omega
  have hlarge : 100 ≤ t := by dsimp [K] at ht; nlinarith
  have hroom : c + (d+b+1)*m < a*m := by dsimp [a]; nlinarith [Nat.mul_le_mul_left c hmp]
  refine ⟨4*(t/5),a*m+1,t-a*m,hmp,?_,?_,?_,?_⟩
  · omega
  · omega
  · omega
  · change c + (t-a*m) + (d+b+1)*m < t
    omega

end E713.Pattern

/- Uniform degeneracy bound for the pattern graph. -/

namespace E713.Pattern

open scoped Classical in
theorem graph_uniform_degenerate (F : Pattern) (M : ℕ) :
    ∃ k' : ℕ, ∀ t, ∀ S : Finset (Vertex F M t), S.Nonempty →
      ∃ w ∈ S, (S.filter ((F.graph M t).Adj · w)).card ≤ k' := by
  classical
  refine ⟨2 + Fintype.card (Core F M), ?_⟩
  intro t S hS
  by_cases he : ∃ b : Book F M, ∃ i : Fin (b.length t), ∃ s : Bool, Vertex.ear b i s ∈ S
  · obtain ⟨b, i, s, hi⟩ := he
    refine ⟨.ear b i s, hi, ?_⟩
    let p : Finset (Vertex F M t) :=
      { .core (if s then b.right else b.left), .ear b i (!s) }
    have hsub : S.filter ((F.graph M t).Adj · (.ear b i s)) ⊆ p := by
      intro x hx
      have h := (Finset.mem_filter.mp hx).2
      rw [graph, SimpleGraph.fromRel_adj] at h
      rcases h.2 with h | h <;> cases s <;> cases h <;> simp [p]
    exact (Finset.card_le_card hsub).trans ((Finset.card_le_two).trans (by omega))
  · obtain ⟨w, hw⟩ := hS
    refine ⟨w, hw, ((Finset.card_filter_le ..).trans ?_)⟩
    have hsub : S ⊆ Finset.univ.image (@Vertex.core F M t) := by
      intro x hx
      cases x with
      | core c => exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
      | ear b i s => exact False.elim (he ⟨b, i, s, hx⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))

end E713.Pattern

/- # Injectively extending previously placed vertices by private neighbors -/

namespace E713.Pattern

open SimpleGraph Finset

/-- Adjoin one distinct private neighbor for every prescribed leaf, while fixing the old embedding. -/
theorem exists_private_neighbors {A B V : Type*} [Fintype A] [Fintype B] [Fintype V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj] (a : A ↪ V) (pred : B → A)
    (hdeg : ∀ x : V, Fintype.card A + Fintype.card B < (Q.neighborFinset x).card) :
    ∃ h : A ⊕ B ↪ V, (∀ x, h (.inl x) = a x) ∧
      ∀ b, Q.Adj (h (.inl (pred b))) (h (.inr b)) := by
  classical
  let T := (univ : Finset A).map a
  let N := fun b : B ↦ Q.neighborFinset (a (pred b))
  let C := fun b : B ↦ N b \ T
  have hC (b : B) : Fintype.card B ≤ (C b).card := by
    have h₁ := hdeg (a (pred b))
    change Fintype.card A + Fintype.card B < (N b).card at h₁
    have h₂ : (T ∩ N b).card ≤ Fintype.card A :=
      (card_le_card inter_subset_left).trans_eq (by simp [T])
    change Fintype.card B ≤ (N b \ T).card
    rw [card_sdiff]; omega
  obtain ⟨f, hf, hfC⟩ := (all_card_le_biUnion_card_iff_exists_injective C).mp <| by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · simp
    · exact (card_le_univ s).trans ((hC b).trans (card_le_card (subset_biUnion_of_mem C hb)))
  have hnot (b : B) : f b ∉ T := (mem_sdiff.mp (hfC b)).2
  have hne (x : A) (b : B) : a x ≠ f b := by
    rintro h; apply hnot b; exact mem_map.mpr ⟨x, mem_univ _, h⟩
  let h : A ⊕ B → V := Sum.elim a f
  refine ⟨⟨h, ?_⟩, fun _ ↦ rfl, fun b ↦ (Q.mem_neighborFinset _ _).mp (mem_sdiff.mp (hfC b)).1⟩
  rintro (x | b) (y | c) he
  · exact congrArg Sum.inl (a.injective he)
  · exact (hne x c he).elim
  · exact (hne y b he.symm).elim
  · exact congrArg Sum.inr (hf he)

end E713.Pattern

/- # Realizing the fixed palette of the hub graph near a prescribed pattern -/

namespace E713.Pattern

open SimpleGraph

/-- A realization of the pattern in a quotient of large enough minimum degree
extends to a realization of all palette adjacencies with distinct classes. -/
lemma realizeBags {F : E713.Pattern} (k : ℕ) {V : Type*} [Fintype V] (Q : SimpleGraph V)
    [DecidableRel Q.Adj] (hF : F.Occurs Q)
    (hd : ∀ v, Fintype.card (Bag F k) < (Q.neighborFinset v).card) :
    ∃ a : Bag F k ↪ V, ∀ t (pay : Book F k → ℕ) (x y : Vertex F k t), (F.graph k t).Adj x y →
      Q.Adj (a (bagOf pay x)) (a (bagOf pay y)) := by
  classical
  obtain ⟨f,hfinj,hfe⟩ := hF
  have hbn (v : V) := hd v
  simp only [Bag,Slot,Fintype.card_sum] at hbn
  obtain ⟨g,hg,hgb⟩ := exists_private_neighbors Q (⟨f,hfinj⟩ : F.Role ↪ V) (owner (F:=F) (k:=k))
    (fun v ↦ by have h := hbn v; simp only [Role,Fintype.card_sum] at *; omega)
  obtain ⟨a,ha,har⟩ := exists_private_neighbors Q g id (fun v ↦ by
    simpa only [Bag, Fintype.card_sum] using hd v)
  exact ⟨a, fun _ pay _ _ hxy ↦ bagOf_adj Q a pay (by
    intro e; simp only [ha, hg, Function.Embedding.coeFn_mk]; exact hfe e) (by
    intro b; simpa only [ha] using hgb b) har hxy⟩

end E713.Pattern

/- # Embedding a degenerate graph in prescribed near-complete classes -/

namespace Erdos713.Pin

open Finset SimpleGraph
open scoped Classical

/-- Greedy lifting with both prescribed (disjoint) classes and prescribed edges.
The domain only needs to be degenerate; no bound on its maximum degree is necessary. -/
lemma greedyLift {W U I : Type*} [Fintype W] [Nonempty U]
    (H : SimpleGraph W) (G : SimpleGraph U) (classOf : W → I) (C : I → Finset U)
    (k e : ℕ)
    (hsep : ∀ ⦃i j x⦄, x ∈ C i → x ∈ C j → i = j)
    (hpeel : ∀ S : Finset W, S.Nonempty → ∃ w ∈ S, (S.filter (H.Adj · w)).card ≤ k)
    (hmiss : ∀ ⦃v w⦄, H.Adj v w → ∀ x ∈ C (classOf v),
      ((C (classOf w)).filter fun y ↦ ¬ G.Adj x y).card ≤ e)
    (hroom : ∀ i, (univ.filter (fun w : W ↦ classOf w = i)).card + k*e < (C i).card) :
    ∃ f : H.Copy G, ∀ w, f w ∈ C (classOf w) := by
  classical
  have main : ∀ S : Finset W, ∃ f : W → U, (∀ w ∈ S, f w ∈ C (classOf w)) ∧
      Set.InjOn f (S : Set W) ∧ ∀ v ∈ S, ∀ w ∈ S, H.Adj v w → G.Adj (f v) (f w) := by
    intro S
    induction S using Finset.strongInductionOn
    rename_i S ih
    by_cases hS : S.Nonempty
    · obtain ⟨w, hw, hdeg⟩ := hpeel S hS
      let T := S.erase w
      obtain ⟨f, hmem, hinj, hadj⟩ := ih T (erase_ssubset hw)
      let used := (T.filter (fun v ↦ classOf v = classOf w)).image f
      let oldN := S.filter (H.Adj · w)
      let badv := fun v ↦ (C (classOf w)).filter (fun y ↦ ¬ G.Adj (f v) y)
      let ban := used ∪ oldN.biUnion badv
      have hused : used.card ≤ (univ.filter (fun v ↦ classOf v = classOf w)).card :=
        card_image_le.trans (card_le_card (filter_subset_filter _ (subset_univ _)))
      have hold {v} (hv : v ∈ oldN) : v ∈ T :=
        mem_erase.mpr ⟨(mem_filter.mp hv).2.ne, (mem_filter.mp hv).1⟩
      have hbadd : (oldN.biUnion badv).card ≤ k*e :=
        (card_biUnion_le_card_mul _ _ _ (fun v hv ↦
          hmiss (mem_filter.mp hv).2 (f v) (hmem v (hold hv)))).trans
          (Nat.mul_le_mul_right e hdeg)
      obtain ⟨y, hy, hban⟩ := exists_mem_notMem_of_card_lt_card
        (s := ban) (t := C (classOf w)) ((card_union_le ..).trans_lt <|
          (Nat.add_le_add hused hbadd).trans_lt (hroom _))
      have hfree {v} (hv : v ∈ T) : f v ≠ y := by
        rintro rfl
        exact hban (mem_union_left _ (mem_image.mpr
          ⟨v, mem_filter.mpr ⟨hv, hsep (hmem v hv) hy⟩, rfl⟩))
      have hnice {v} (hv : v ∈ S) (h : H.Adj v w) : G.Adj (f v) y := by
        by_contra hn
        exact hban (mem_union_right _ (mem_biUnion.mpr
          ⟨v, mem_filter.mpr ⟨hv,h⟩, mem_filter.mpr ⟨hy,hn⟩⟩))
      let g := Function.update f w y
      have hgw : g w = y := Function.update_self ..
      have hgold {v} (hv : v ≠ w) : g v = f v := Function.update_of_ne hv ..
      refine ⟨g, ?_, ?_, ?_⟩
      · intro v hv
        by_cases he : v = w
        · simpa [he, hgw] using hy
        · rw [hgold he]; exact hmem _ (mem_erase.mpr ⟨he,hv⟩)
      · intro a ha b hb hab
        by_cases ea : a = w <;> by_cases eb : b = w
        · exact ea.trans eb.symm
        · rw [ea,hgw,hgold eb] at hab
          exact ((hfree (mem_erase.mpr ⟨eb,hb⟩)) hab.symm).elim
        · rw [eb,hgw,hgold ea] at hab
          exact ((hfree (mem_erase.mpr ⟨ea,ha⟩)) hab).elim
        · rw [hgold ea,hgold eb] at hab
          exact hinj (mem_erase.mpr ⟨ea,ha⟩) (mem_erase.mpr ⟨eb,hb⟩) hab
      · intro a ha b hb hab
        by_cases ea : a = w
        · subst a
          rw [hgw, hgold hab.ne.symm]
          exact (hnice hb hab.symm).symm
        by_cases eb : b = w
        · subst b
          rw [hgw, hgold ea]
          exact hnice ha hab
        rw [hgold ea, hgold eb]
        exact hadj _ (mem_erase.mpr ⟨ea,ha⟩) _ (mem_erase.mpr ⟨eb,hb⟩) hab
    · exact ⟨fun _ ↦ Classical.arbitrary _, by simp [not_nonempty_iff_eq_empty.mp hS],
        by simp [not_nonempty_iff_eq_empty.mp hS], by simp [not_nonempty_iff_eq_empty.mp hS]⟩
  obtain ⟨f,hf,hinj,ha⟩ := main univ
  let h : H →g G := ⟨f, fun {v w} ↦ ha v (mem_univ _) w (mem_univ _)⟩
  exact ⟨h.toCopy (fun {v w} ↦ hinj (mem_univ _) (mem_univ _)),fun w ↦ hf w (mem_univ _)⟩

/-- A bounded core with independently bounded satellite degrees gives hereditary degeneracy. -/
lemma peeledByCore {W : Type*} [Fintype W] (H : SimpleGraph W) (core : Finset W) (k : ℕ)
    (hcore : core.card ≤ k) (hdeg : ∀ v ∉ core, (univ.filter (H.Adj · v)).card ≤ k) :
    ∀ S : Finset W, S.Nonempty → ∃ w ∈ S, (S.filter (H.Adj · w)).card ≤ k := by
  intro S hS
  by_cases h : S ⊆ core
  · obtain ⟨w,hw⟩ := hS
    exact ⟨w, hw, (card_filter_le ..).trans ((card_le_card h).trans hcore)⟩
  · obtain ⟨w,hw,hw'⟩ := not_subset.mp h
    exact ⟨w,hw, (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hdeg _ hw')⟩

end Erdos713.Pin

/- # Cleaning nearly complete finite class pairs -/

namespace Erdos713.BagClean

open Finset
open scoped Classical

variable {V W I : Type*}

/-- Missing pairs in a finite rectangle, counted fiberwise. -/
theorem missing_pairs_eq (R : V → W → Prop) (S : Finset V) (T : Finset W) :
    ((S ×ˢ T).filter fun p ↦ ¬ R p.1 p.2).card =
      ∑ x ∈ S, (T.filter fun y ↦ ¬ R x y).card := by
  rw [card_filter, sum_product]
  simp only [card_filter]

/-- A relation with fewer than `(b+1)*r` missing pairs has at most `b`
rows missing at least `r` partners. -/
theorem bad_rows_card_le {R : V → W → Prop} {S : Finset V} {T : Finset W} {b r : ℕ}
    (h : ((S ×ˢ T).filter fun p ↦ ¬ R p.1 p.2).card < (b+1)*r) :
    (S.filter fun x ↦ r ≤ (T.filter fun y ↦ ¬ R x y).card).card ≤ b := by
  let B := S.filter fun x ↦ r ≤ (T.filter fun y ↦ ¬ R x y).card
  change B.card ≤ b
  rw [missing_pairs_eq] at h
  by_contra! hb
  have hr : (b+1)*r ≤ ∑ x ∈ S, (T.filter fun y ↦ ¬ R x y).card := by
    calc
      (b+1)*r ≤ B.card*r := Nat.mul_le_mul_right r hb
      _ = ∑ _x ∈ B, r := by simp
      _ ≤ ∑ x ∈ B, (T.filter fun y ↦ ¬ R x y).card :=
        sum_le_sum fun _ hx ↦ (mem_filter.mp hx).2
      _ ≤ ∑ x ∈ S, (T.filter fun y ↦ ¬ R x y).card := sum_le_sum_of_subset (filter_subset ..)
  exact h.not_ge hr

/-- Uniform finite union bound. -/
theorem card_biUnion_bound (s : Finset I) (B : I → Finset V) (r : ℕ)
    (hB : ∀ i ∈ s, (B i).card ≤ r) : (s.biUnion B).card ≤ s.card * r := by
  calc
    _ ≤ ∑ i ∈ s, (B i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ s, r := sum_le_sum hB
    _ = s.card * r := by simp

/-- Given class bags with at most `m²` missing pairs per allowed class pair,
retain all but `m` times the number of classes from each bag. Every retained row
has at most `m` missing partners in every adjacent original or cleaned bag.
Take `J` and `R` to be the adjacency relations of the class graph and host.
No disjointness of the bags is needed for this cleaning operation. -/
theorem exists_clean_classes [Fintype I] (J : I → I → Prop) (R : V → V → Prop)
    (S : I → Finset V) {m : ℕ} (h : ∀ i j, J i j →
      (((S i) ×ˢ (S j)).filter fun p ↦ ¬ R p.1 p.2).card ≤ m*m) :
    ∃ C : I → Finset V,
      (∀ i, C i ⊆ S i) ∧
      (∀ i, (S i \ C i).card ≤ m * Fintype.card I) ∧
      (∀ i, (S i).card ≤ (C i).card + m * Fintype.card I) ∧
      (∀ i j, J i j → ∀ x ∈ C i, ((S j).filter fun y ↦ ¬ R x y).card ≤ m) ∧
      (∀ i j, J i j → ∀ x ∈ C i, ((C j).filter fun y ↦ ¬ R x y).card ≤ m) := by
  let B (i j : I) := if J i j then
    (S i).filter fun x ↦ m+1 ≤ ((S j).filter fun y ↦ ¬ R x y).card else ∅
  have hB (i j : I) : (B i j).card ≤ m := by
    by_cases hij : J i j
    · simp only [B, if_pos hij]
      exact bad_rows_card_le ((h i j hij).trans_lt (by nlinarith))
    · simp [B, hij]
  let D (i : I) := (univ : Finset I).biUnion (B i)
  have hD (i : I) : (D i).card ≤ m * Fintype.card I := by
    simpa [D, Nat.mul_comm] using card_biUnion_bound univ (B i) m fun j _ ↦ hB i j
  let C (i : I) := S i \ D i
  have hC (i : I) : C i ⊆ S i := sdiff_subset
  have hdiff (i : I) : (S i \ C i).card ≤ m * Fintype.card I := by
    rw [show S i \ C i = S i ∩ D i from sdiff_sdiff_self_left ..]
    exact (card_le_card inter_subset_right).trans (hD i)
  have hrow (i j : I) (hij : J i j) (x : V) (hx : x ∈ C i) :
      ((S j).filter fun y ↦ ¬ R x y).card ≤ m := by
    by_contra! hm
    exact (mem_sdiff.mp hx).2 <| mem_biUnion.mpr ⟨j, mem_univ _, by
      simpa [B, hij, hC i hx] using hm⟩
  refine ⟨C, hC, hdiff, ?_, hrow, ?_⟩
  · intro i
    have heq := card_sdiff_add_card_eq_card (hC i)
    have hh := hdiff i
    omega
  · intro i j hij x hx
    exact (card_le_card (filter_subset_filter _ (hC j))).trans (hrow i j hij x hx)

end Erdos713.BagClean

/- # Class loads for the ear allocation -/

namespace E713.Pattern

open Finset Function
open scoped Classical

variable {F : Pattern} {k t : ℕ} {X Y : Type*}

private def earData : Vertex F k t → Core F k ⊕ ((b : Book F k) × Fin (b.length t))
  | .core c => .inl c
  | .ear b i _ => .inr ⟨b, i⟩

private lemma general_color_bound [DecidableEq X] [DecidableEq Y] (color : Vertex F k t → X) (slot : X → Y)
    (payer : (b : Book F k) → Fin (b.length t) → Y)
    (earSlot : ∀ b i s, slot (color (.ear b i s)) = payer b i)
    (hne : ∀ b i, color (.ear b i true) ≠ color (.ear b i false)) (g : X) :
    (univ.filter fun x => color x = g).card ≤ Fintype.card (Core F k) +
      ∑ b, (univ.filter fun i => payer b i = slot g).card := by
  let A (b : Book F k) := univ.filter fun i => payer b i = slot g
  let T : Finset (Core F k ⊕ ((b : Book F k) × Fin (b.length t))) := univ.disjSum (univ.sigma A)
  suffices h : (univ.filter fun v => color v = g).card ≤ T.card by simpa [T,A] using h
  apply Finset.card_le_card_of_injOn earData
  · intro v hv
    have hc := (mem_filter.mp hv).2
    cases v with
    | core c => simp [earData, T]
    | ear b i s => simp [earData, T,A,← hc,earSlot]
  · intro v hv w hw eq
    have hc : color v = color w := (mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm
    cases v with
    | core c => cases w <;> simp_all [earData]
    | ear b i s => cases w with
      | core c => simp [earData] at eq
      | ear b' i' s' =>
        obtain ⟨rfl, hi⟩ : b = b' ∧ HEq i i' := by simpa [earData] using eq
        cases eq_of_heq hi
        cases s <;> cases s'
        · rfl
        · exact (hne _ _ hc.symm).elim
        · exact (hne _ _ hc).elim
        · rfl

private def paidSlot (pay : Book F k → ℕ) (b : Book F k) (i : Fin (b.length t)) : Slot F k :=
  if i.val < pay b then .inl (owner b) else .inr b

private lemma paid_left (pay : Book F k → ℕ) (b : Book F k) (i : Fin (b.length t)) (r : F.Role) :
    paidSlot pay b i = .inl r ↔ i.val < pay b ∧ owner b = r := by
  by_cases h : i.val < pay b <;> simp [paidSlot,h]

private lemma paid_right (pay : Book F k → ℕ) (b : Book F k) (i : Fin (b.length t)) (b' : Book F k) :
    paidSlot pay b i = .inr b' ↔ ¬i.val < pay b ∧ b = b' := by
  by_cases h : i.val < pay b <;> simp [paidSlot,h]

private lemma cut_lt_le (m p : ℕ) : (univ.filter fun i : Fin m => i.val < p).card ≤ p := by
  apply le_trans (?_ : _ ≤ (range p).card) (by simp)
  exact card_le_card_of_injOn Fin.val (fun i hi => mem_range.mpr (mem_filter.mp hi).2) Fin.val_injective.injOn

private lemma cut_not_lt_le (m p : ℕ) : (univ.filter fun i : Fin m => ¬i.val < p).card ≤ m-p := by
  apply le_trans (?_ : _ ≤ (range (m-p)).card) (by simp)
  apply card_le_card_of_injOn (fun i : Fin m => i.val-p)
  · intro i hi
    have h := (mem_filter.mp hi).2
    apply mem_range.mpr; dsimp; omega
  · intro i hi j hj h
    have hi' := (mem_filter.mp hi).2; have hj' := (mem_filter.mp hj).2
    dsimp at h; apply Fin.ext; omega

/-- Number of vertices of the pattern allocated either to an anchor or to its reservoir. -/
theorem card_bagOf_le (pay : Book F k → ℕ) (pRole pTest rightMax : ℕ)
    (hr : ∀ r, pay (.role r) ≤ pRole) (ht : ∀ e j s, pay (.tester e j s) ≤ pTest)
    (hb : ∀ b : Book F k, b.length t - pay b ≤ rightMax) (g : Bag F k) :
    (univ.filter (fun v : Vertex F k t => bagOf pay v = g)).card ≤ Fintype.card (Core F k) +
      max (pRole + Fintype.card (Book F k) * pTest) rightMax := by
  apply (general_color_bound (t := t) (bagOf pay) (Sum.elim id id) (paidSlot pay) ?_ ?_ g).trans
  · apply Nat.add_le_add_left
    generalize Sum.elim id id g = z
    cases z with
    | inl r =>
      apply le_trans _ (Nat.le_max_left _ _)
      have hl (b : Book F k) : (univ.filter (fun i : Fin (b.length t) => paidSlot pay b i = .inl r)).card ≤ pay b := by
        apply le_trans (card_le_card ?_) (cut_lt_le _ _)
        intro i hi
        exact mem_filter.mpr ⟨mem_univ _, ((paid_left pay b i r).mp (mem_filter.mp hi).2).1⟩
      calc
        _ ≤ ∑ b : Book F k, ((if b = Book.role r then pRole else 0) + pTest) := by
          apply sum_le_sum; intro b _
          cases b with
          | role r' =>
            by_cases h : r' = r
            · subst r'; simpa using (hl (.role r)).trans ((hr r).trans (Nat.le_add_right pRole pTest))
            · simp [paid_left,owner,h]
          | tester e j s => simpa using (hl (.tester e j s)).trans (ht e j s)
        _ = _ := by simp [sum_add_distrib]
    | inr b' =>
      apply le_trans _ (Nat.le_max_right _ _)
      calc
        _ ≤ ∑ b : Book F k, if b = b' then rightMax else 0 := by
          apply sum_le_sum; intro b _
          by_cases h : b = b'
          · subst b
            simpa only [paid_right, and_true, if_true, eq_self] using (cut_not_lt_le (b'.length t) (pay b')).trans (hb b')
          · simp [paid_right,h]
        _ = _ := by simp
  · intro b i s
    cases s <;> by_cases h : i.val < pay b <;> simp [paidSlot, bagOf, h]
  · intro b i; by_cases h : i.val < pay b <;> simp [bagOf, h]

end E713.Pattern

/- # Lifting a quotient occurrence in dense approximate clone classes -/

namespace E713.Pattern

open SimpleGraph Finset
open scoped Classical

universe u v

/-- A single tolerance and degree threshold, depending only on the original pattern and
the fixed chain length, suffices to lift the hub graph for every sufficiently large
clone capacity. No rate of convergence of class quality in this capacity is required. -/
theorem nearBlowLift (F : Pattern) (k : ℕ) :
    ∃ K > 0, ∀ t ≥ K, ∀ {V : Type u} {U : Type v} [Fintype V] [Nonempty U]
      (Q : SimpleGraph V) [DecidableRel Q.Adj] (G : SimpleGraph U) (C : V → Finset U),
      (∀ ⦃i j x⦄, x ∈ C i → x ∈ C j → i = j) →
      (∀ i, t ≤ (C i).card + t/K) →
      (∀ i j, Q.Adj i j → (((C i) ×ˢ (C j)).filter (fun z ↦ ¬ G.Adj z.1 z.2)).card ≤ (t/K)^2) →
      (∀ i, K ≤ (Q.neighborFinset i).card) → F.Occurs Q → (F.graph k t).IsContained G := by
  classical
  obtain ⟨d,hd⟩ := graph_uniform_degenerate F k
  let N := Fintype.card (Book F k)
  let Cn := Fintype.card (Core F k)
  let B := Fintype.card (Bag F k)
  obtain ⟨K,hKB,hK⟩ := hubBudget N Cn d B
  refine ⟨K,by omega,?_⟩
  intro t ht V U _ _ Q _ G C hsep hsize hmiss hdeg hF
  let m := t/K
  obtain ⟨p,q,r,hm,hpq,hrole,htest,hroom⟩ := hK t ht
  let pay : Book F k → ℕ := fun b ↦ match b with | .role _ => p | .tester .. => q
  let κ : Vertex F k t → Bag F k := bagOf pay
  have hload (g : Bag F k) : (univ.filter fun w ↦ κ w = g).card ≤ Cn + r := by
    have hcap := card_bagOf_le (t:=t) pay p q r (by intro r; rfl) (by intros; rfl)
      (by intro b; cases b with | role => exact hrole | tester => exact htest) g
    exact hcap.trans (Nat.add_le_add_left (max_le hpq le_rfl) _)
  obtain ⟨a,ha⟩ := realizeBags k Q hF (fun v ↦ hKB.trans_le (hdeg v))
  obtain ⟨S,hS,_,hp,hb0,hb⟩ := Erdos713.BagClean.exists_clean_classes
    (fun i j : Bag F k ↦ Q.Adj (a i) (a j)) G.Adj (fun i ↦ C (a i)) (m:=m)
    (by intro i j h; simpa only [m, pow_two] using hmiss (a i) (a j) h)
  obtain ⟨f, _⟩ := Erdos713.Pin.greedyLift (F.graph k t) G κ S d m
    (fun {i j x} hi hj ↦ a.injective (hsep (hS i hi) (hS j hj))) (hd t)
    (fun {_ _} h ↦ hb _ _ (ha t pay _ _ h)) (by
      intro i
      have h₀ := hp i; change (C (a i)).card ≤ (S i).card + m*B at h₀
      have h₁ := hsize (a i); change t ≤ (C (a i)).card + m at h₁
      change Cn + r + (d + B + 1)*m < t at hroom
      have h := hload i
      apply lt_of_le_of_lt (b := Cn + r + d*m)
      · apply Nat.add_le_add_right
        convert h using 2
        ext
        simp
      simp only [Nat.add_mul, Nat.one_mul] at hroom
      rw [Nat.mul_comm m B] at h₀
      omega)
  exact ⟨f⟩

end E713.Pattern
