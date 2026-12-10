import Submission.Contracts

/-! Counting ordered paths by their contiguous windows. -/
namespace E571.HE
open SimpleGraph Finset Function
variable {V : Type}

@[simp] theorem mem_fib {j : ℕ} {S : Finset (Seq V j)} {p : Seq V j} {x y : V} :
    p ∈ fiber S x y ↔ p ∈ S ∧ p 0 = x ∧ p (Fin.last j) = y := by
  classical
  exact mem_filter

@[simp] theorem mem_adm [Fintype V] {G : SimpleGraph V} {good : ∀ i, Finset (Seq V i)}
    {j : ℕ} {p : Seq V j} : p ∈ admissible G good j ↔ Path G p ∧
      ∀ i l (h : i+l ≤ j), 0 < l → l < j → win p i l h ∈ good l := by
  classical
  simp [admissible]

@[simp] theorem mem_rch {j : ℕ} {S : Finset (Seq V j)} {p : Seq V j} {L : ℕ} :
    p ∈ rich S L ↔ p ∈ S ∧ L < (fiber S (p 0) (p (.last j))).card := by
  classical
  exact mem_filter

@[simp] theorem win_start {j i n : ℕ} (p : Seq V j) (h : i+n ≤ j) :
    win p i n h 0 = p ⟨i, by omega⟩ := by simp [win]

@[simp] theorem win_end {j i n : ℕ} (p : Seq V j) (h : i+n ≤ j) :
    win p i n h (Fin.last n) = p ⟨i+n, by omega⟩ := rfl

/-- A prefix and suffix meeting at position `i` determine the whole function. -/
theorem split_ext {j i : ℕ} (hi : i ≤ j) {p q : Seq V j}
    (hp : win p 0 i (by omega) = win q 0 i (by omega))
    (ht : win p i (j-i) (by omega) = win q i (j-i) (by omega)) : p = q := by
  funext t
  by_cases h : t.val ≤ i
  · simpa [win] using congrFun hp (⟨t.val, by omega⟩ : Fin (i+1))
  · have eq : (⟨i+(t.val-i), by omega⟩ : Fin (j+1)) = t := Fin.ext (by change i+(t.val-i) = t.val; omega)
    exact eq ▸ congrFun ht (⟨t.val-i, by omega⟩ : Fin ((j-i)+1))

/-- At fixed initial vertex, deleting it is injective. -/
theorem tail_ext {n : ℕ} {p q : Seq V (n+1)} (h0 : p 0 = q 0)
    (h : win p 1 n (by omega) = win q 1 n (by omega)) : p = q := by
  funext t
  by_cases ht : t.val = 0
  · exact (show t = 0 from Fin.ext ht) ▸ h0
  · have eq : (⟨1+(t.val-1), by omega⟩ : Fin ((n+1)+1)) = t := Fin.ext (by change 1+(t.val-1) = t.val; omega)
    exact eq ▸ congrFun h (⟨t.val-1, by omega⟩ : Fin (n+1))

/-- At fixed final vertex, deleting it is injective. -/
theorem init_ext {n : ℕ} {p q : Seq V (n+1)} (hl : p (.last (n+1)) = q (.last (n+1)))
    (h : win p 0 n (by omega) = win q 0 n (by omega)) : p = q := by
  funext t
  by_cases ht : t.val ≤ n
  · simpa [win] using congrFun h (⟨t.val, by omega⟩ : Fin (n+1))
  · exact (show t = Fin.last (n+1) from Fin.ext (by simp; omega)) ▸ hl

/-- Vertices reachable in exactly `k` ordinary steps. -/
noncomputable def layer [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) : ℕ → Finset V
  | 0 => {a}
  | k+1 => open Classical in (layer G a k).biUnion (fun v ↦ G.neighborFinset v)

theorem card_layer [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {b : ℕ}
    (hb : ∀ v, G.degree v ≤ b) (a : V) (n : ℕ) : (layer G a n).card ≤ b^n := by
  classical
  induction n with
  | zero => simp [layer]
  | succ n ih =>
    calc (layer G a (n+1)).card ≤ (layer G a n).card*b :=
            card_biUnion_le_card_mul _ _ _ fun v _ ↦ (G.card_neighborFinset_eq_degree v).le.trans (hb v)
         _ ≤ b^(n+1) := by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih

theorem segment_layer [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {j : ℕ}
    {p : Seq V j} (hp : Path G p) (a n : ℕ) (h : a+n ≤ j) :
    p ⟨a+n, by omega⟩ ∈ layer G (p ⟨a, by omega⟩) n := by
  classical
  induction n with
  | zero => simp [layer]
  | succ n ih =>
    refine mem_biUnion.mpr ⟨_, ih (by omega), ?_⟩
    exact (G.mem_neighborFinset _ _).2 (hp.2 ⟨a+n, by omega⟩)

/-- With fixed ends, paths using `b` at an internal position inject into a product
of two bounded good-path fibers. -/
theorem through_bound [Fintype V] (G : SimpleGraph V) (good : ∀ i, Finset (Seq V i))
    {j F : ℕ} (hf : ∀ i, 0 < i → i < j → ∀ x y, (fiber (good i) x y).card ≤ F)
    (x y b : V) (t : Fin (j+1)) (h0 : t ≠ 0) (hj : t ≠ Fin.last j) :
    (open Classical in ((fiber (admissible G good j) x y).filter fun p ↦ p t = b).card) ≤ F*F := by
  classical
  have hi : 0 < t.val := by by_contra! h; exact h0 (Fin.ext (by change t.val = 0; omega))
  have hl : t.val < j := by by_contra! h; exact hj (Fin.ext (by change t.val = j; omega))
  let A := fiber (good t.val) x b
  let C := fiber (good (j-t.val)) b y
  calc _ ≤ (A ×ˢ C).card := by
         refine card_le_card_of_injOn (fun p ↦ (win p 0 t.val (by omega), win p t.val (j-t.val) (by omega))) ?_ ?_
         · intro p hp
           obtain ⟨hp, hb⟩ := mem_filter.mp hp
           obtain ⟨had, hx, hy⟩ := mem_fib.mp hp
           have hw := (mem_adm.mp had).2
           refine mem_product.mpr ⟨mem_fib.mpr ⟨hw 0 t.val (by omega) hi hl, ?_, ?_⟩,
             mem_fib.mpr ⟨hw t.val (j-t.val) (by omega) (by omega) (by omega), ?_, ?_⟩⟩
           · simpa using hx
           · simpa using hb
           · simpa using hb
           · have e : (⟨t.val+(j-t.val), by omega⟩ : Fin (j+1)) = Fin.last j :=
               Fin.ext (Nat.add_sub_of_le hl.le)
             exact (congrArg p e).trans hy
         · intro p hp q hq h
           exact split_ext hl.le (congrArg Prod.fst h) (congrArg Prod.snd h)
       _ = A.card*C.card := card_product ..
       _ ≤ F*F := Nat.mul_le_mul (hf _ hi hl _ _) (hf _ (by omega) (by omega) _ _)

/-- Richness supplies a link whose interior avoids any prescribed small forbidden set. -/
theorem avoiding_link [Fintype V] (G : SimpleGraph V) (good : ∀ i, Finset (Seq V i))
    {j F M : ℕ} (hf : ∀ i, 0 < i → i < j → ∀ x y, (fiber (good i) x y).card ≤ F)
    (x y : V) (hr : j*(M*(F*F)) < (fiber (admissible G good j) x y).card)
    (B : Finset V) (hB : B.card ≤ M) : ∃ p : Seq V j,
    Path G p ∧ p 0 = x ∧ p (.last j) = y ∧ ∀ t, t ≠ 0 → t ≠ .last j → p t ∉ B := by
  classical
  let S := fiber (admissible G good j) x y
  let T := univ.filter fun t : Fin (j+1) ↦ t ≠ 0 ∧ t ≠ .last j
  let hit (t : Fin (j+1)) (b : V) := S.filter fun p ↦ p t = b
  let bad := T.biUnion fun t ↦ B.biUnion (hit t)
  have hc : bad.card ≤ T.card*(B.card*(F*F)) := by
    apply card_biUnion_le_card_mul
    intro t ht
    apply card_biUnion_le_card_mul
    intro b _
    exact through_bound G good hf x y b t (mem_filter.mp ht).2.1 (mem_filter.mp ht).2.2
  have hTsub : T ⊆ (univ : Finset (Fin (j+1))).erase 0 :=
    fun t ht ↦ mem_erase.mpr ⟨(mem_filter.mp ht).2.1, mem_univ _⟩
  have hT : T.card ≤ j := by simpa using card_le_card hTsub
  have hlt : bad.card < S.card := lt_of_le_of_lt (hc.trans (Nat.mul_le_mul hT (Nat.mul_le_mul_right _ hB))) hr
  obtain ⟨p, hp, hclean⟩ := not_subset.mp (fun hs : S ⊆ bad ↦ hlt.not_ge (card_le_card hs))
  obtain ⟨had, hx, hy⟩ := mem_fib.mp hp
  refine ⟨p, (mem_adm.mp had).1, hx, hy, ?_⟩
  intro t h0 hj hb
  exact hclean (mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, h0, hj⟩,
    mem_biUnion.mpr ⟨p t, hb, mem_filter.mpr ⟨hp, rfl⟩⟩⟩)

end E571.HE
