import Submission.FanSpine713
import Submission.StabDefs713

/-!
# Ordinary book-free flag estimates

All counts are on a single finite ordinary simple graph, with no assumed
bipartition. `list G L v` consists of the centre and all its heavy mates,
for a real codegree threshold `L`. The counts use the exact quantities
`Erdos713.Stab.a`, `.codeg`, `.bad`, `.flags` and `.d`.
-/

namespace Erdos713.FanBook
open Finset SimpleGraph Function Erdos713.Wire Erdos713.Stab
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {T : ℕ} {L : ℝ} {v x y w : V}

/-- The centre is always listed, regardless of its own degree. -/
noncomputable def list (G : SimpleGraph V) (L : ℝ) (v : V) : Finset V :=
  univ.filter fun w => w = v ∨ L ≤ codeg G v w

@[simp] theorem mem_list : w ∈ list G L v ↔ w = v ∨ L ≤ codeg G v w := by simp [list]

@[simp] theorem self_mem_list (G : SimpleGraph V) (L : ℝ) (v : V) : v ∈ list G L v := by simp

theorem codeg_symm (G : SimpleGraph V) (v w : V) : codeg G v w = codeg G w v := by
  simp only [codeg, inter_comm]

theorem list_symm : w ∈ list G L v ↔ v ∈ list G L w := by
  rw [mem_list, mem_list, codeg_symm G v w, eq_comm]

/-- The off-diagonal members of a list. -/
noncomputable abbrev mates (G : SimpleGraph V) (L : ℝ) (v : V) : Finset V := (list G L v).erase v

theorem mem_mates : w ∈ mates G L v ↔ w ≠ v ∧ L ≤ codeg G v w := by
  simp only [mates, mem_erase, mem_list]; tauto

theorem notMem_list : w ∉ list G L v ↔ w ≠ v ∧ codeg G v w < L := by
  simp only [mem_list, not_or, not_le]

/-- At least `T` heavy mates at one flag give a rooted `T`-book. All anchors
are reserved *before* choosing the other interiors. -/
theorem hasBook_of_many_mates (hvx : G.Adj v x) (hL : 2*(T:ℝ)+2 ≤ L)
    (hk : T ≤ (N G x ∩ mates G L v).card) : HasBook G T v x := by
  obtain ⟨r, hr⟩ := Embedding.exists_of_card_le_finset (α := Fin T)
    (s := N G x ∩ mates G L v) (by simpa only [Fintype.card_fin] using hk)
  have anc (i : Fin T) : G.Adj x (r i) ∧ r i ≠ v ∧ L ≤ codeg G v (r i) := by
    obtain ⟨hx, hm⟩ := mem_inter.mp (hr (Set.mem_range_self i))
    exact ⟨(G.mem_neighborFinset _ _).mp hx, mem_mates.mp hm⟩
  let B := insert x (univ.map r)
  let S (i : Fin T) := (N G v ∩ N G (r i)) \ B
  have hB : B.card ≤ T+1 := by
    simpa only [card_map, card_univ, Fintype.card_fin] using card_insert_le x (univ.map r)
  have hS (i : Fin T) : T ≤ (S i).card := by
    have h₁ : ((2*T+2 : ℕ) : ℝ) ≤ ((N G v ∩ N G (r i)).card : ℝ) := by
      push_cast; exact hL.trans (anc i).2.2
    have h₂ : 2*T+2 ≤ (N G v ∩ N G (r i)).card := by exact_mod_cast h₁
    have := card_le_card_sdiff_add_card (s := N G v ∩ N G (r i)) (t := B)
    dsimp only [S]; omega
  obtain ⟨f, hf, hw⟩ := (all_card_le_biUnion_card_iff_existsInjective' S).mp (by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · exact (s.card_le_univ.trans (by simpa only [Fintype.card_fin] using hS i)).trans
        (card_le_card (subset_biUnion_of_mem S hi)))
  have hfresh (i : Fin T) : f i ∉ B := (mem_sdiff.mp (hw i)).2
  have hedge (i : Fin T) : G.Adj v (f i) ∧ G.Adj (r i) (f i) := by
    simpa only [mem_inter, N, mem_neighborFinset] using (mem_sdiff.mp (hw i)).1
  refine HasBook.of_pages hvx ⟨f, hf⟩ r (fun i => ⟨(hedge i).1, (hedge i).2.symm, (anc i).1.symm⟩)
    (fun i => ⟨fun he => hfresh i (by
      rw [show f i = x from he]; exact mem_insert_self ..), (anc i).2.1⟩) ?_
  intro i j he
  apply hfresh i
  rw [show f i = r j from he]
  exact mem_insert_of_mem (mem_map_of_mem r (mem_univ j))

/-- At each flag there are fewer than `T` off-diagonal heavy anchors. -/
theorem flag_mates_lt (hG : (book (Fin T)).Free G) (hL : 2*(T:ℝ)+2 ≤ L) (hvx : G.Adj v x) :
    (N G x ∩ mates G L v).card < T :=
  lt_of_not_ge fun hk => free_iff_no_hasBook.mp hG _ _ (hasBook_of_many_mates hvx hL hk)

/-- Sharp per-flag cap, including the centre. -/
theorem a_le (hG : (book (Fin T)).Free G) (hL : 2*(T:ℝ)+2 ≤ L) (hvx : G.Adj v x) :
    a G (list G L) v x ≤ T := by
  have he : (N G x ∩ list G L v).erase v = N G x ∩ mates G L v := by
    ext z; simp only [mates, mem_inter, mem_erase]; tauto
  have hv : v ∈ N G x ∩ list G L v := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hvx.symm, self_mem_list ..⟩
  have hn := card_erase_add_one hv
  rw [he] at hn
  have := flag_mates_lt hG hL hvx
  exact_mod_cast (show (N G x ∩ list G L v).card ≤ T by omega)


/-- Greedy matching/cover dichotomy for an oriented loopless relation. The
resource being consumed is a vertex, irrespective of which role it plays. -/
private theorem packing_or_cover {α : Type*} (R : α → α → Prop) (hne : ∀ a b, R a b → a ≠ b) (k : ℕ) :
    (∃ l r : Fin k ↪ α, (∀ i, R (l i) (r i)) ∧ (∀ i j, l i ≠ r j)) ∨
      ∃ S : Finset α, S.card < 2*k ∧ ∀ a b, R a b → a ∈ S ∨ b ∈ S := by
  induction k with
  | zero =>
    let f : Fin 0 ↪ α := ⟨Fin.elim0, fun {i} => i.elim0⟩
    exact Or.inl ⟨f, f, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    rcases ih with ⟨l, r, hp, hd⟩ | ⟨S, hS, hit⟩
    · let S := (univ.map l) ∪ (univ.map r)
      have hl (i : Fin k) : l i ∈ S := mem_union_left _ (mem_map_of_mem l (mem_univ i))
      have hr (i : Fin k) : r i ∈ S := mem_union_right _ (mem_map_of_mem r (mem_univ i))
      by_cases hc : ∀ a b, R a b → a ∈ S ∨ b ∈ S
      · have hs : S.card ≤ k+k := by simpa only [card_map, card_univ, Fintype.card_fin]
                                         using card_union_le (univ.map l) (univ.map r)
        exact Or.inr ⟨S, by omega, hc⟩
      · push Not at hc
        obtain ⟨a, b, hab, ha, hb⟩ := hc
        have hla : a ∉ Set.range l := by rintro ⟨i, rfl⟩; exact ha (hl i)
        have hrb : b ∉ Set.range r := by rintro ⟨i, rfl⟩; exact hb (hr i)
        refine Or.inl ⟨Fin.Embedding.cons l hla, Fin.Embedding.cons r hrb, ?_, ?_⟩
        · simp only [Fin.Embedding.coe_cons, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
          exact ⟨hab, hp⟩
        · simp only [Fin.Embedding.coe_cons, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
          exact ⟨⟨hne _ _ hab, fun j he => ha (he ▸ hr j)⟩,
            fun i => ⟨fun he => hb (he ▸ hl i), hd i⟩⟩
    · exact Or.inr ⟨S, by omega, hit⟩

omit [Fintype V] in
/-- If the spine is not deep, fewer than `2T` vertices meet every legitimate
page in its interior. The transversal is for *ordinary* vertex disjointness. -/
theorem exists_spine_cover (hn : ¬ HasBook G T v x) (hvx : G.Adj v x) :
    ∃ S : Finset V, S.card < 2*T ∧ ∀ a b, G.Adj v a → G.Adj a b → G.Adj b x →
      a ≠ x → b ≠ v → a ∈ S ∨ b ∈ S := by
  let R (a b : V) := G.Adj v a ∧ G.Adj a b ∧ G.Adj b x ∧ a ≠ x ∧ b ≠ v
  rcases packing_or_cover R (fun _ _ h => h.2.1.ne) T with ⟨l, r, hp, hd⟩ | ⟨S, hS, hit⟩
  · exact (hn (HasBook.of_pages hvx l r (fun i => ⟨(hp i).1, (hp i).2.1, (hp i).2.2.1⟩)
      (fun i => (hp i).2.2.2) hd)).elim
  · exact ⟨S, hS, fun a b ha hab hb hax hbv => hit a b ⟨ha, hab, hb, hax, hbv⟩⟩

/-- Ordered interior pair `(a,b)` of a page `v-a-b-x` with both diagonals
light and off-diagonal. The spine edge is specified by the caller. -/
structure LightPage (G : SimpleGraph V) (L : ℝ) (v x a b : V) : Prop where
  left : G.Adj v a
  middle : G.Adj a b
  right : G.Adj b x
  not_left : a ∉ list G L x
  not_right : b ∉ list G L v

noncomputable def lightDetours (G : SimpleGraph V) (L : ℝ) (v x : V) : Finset (V × V) :=
  univ.filter fun p => LightPage G L v x p.1 p.2

@[simp] theorem mem_lightDetours {p : V × V} : p ∈ lightDetours G L v x ↔ LightPage G L v x p.1 p.2 := by
  simp [lightDetours]

/-- The degree estimate for the oriented link: in *either* role the partner
belongs to an intersection of fewer than `L` neighbours. -/
theorem lightDetours_through_le (G : SimpleGraph V) (hL : 0 ≤ L) (v x z : V) :
    (((lightDetours G L v x).filter fun p => p.1 = z ∨ p.2 = z).card : ℝ) ≤ 2*L := by
  let A : Finset (V × V) := if z ∈ list G L x then ∅ else {z} ×ˢ (N G x ∩ N G z)
  let B : Finset (V × V) := if z ∈ list G L v then ∅ else (N G v ∩ N G z) ×ˢ {z}
  have hA : (A.card : ℝ) ≤ L := by
    dsimp only [A]; split_ifs with h
    · simpa only [card_empty, Nat.cast_zero] using hL
    · simpa only [card_product, card_singleton, one_mul] using (notMem_list.mp h).2.le
  have hB : (B.card : ℝ) ≤ L := by
    dsimp only [B]; split_ifs with h
    · simpa only [card_empty, Nat.cast_zero] using hL
    · simpa only [card_product, card_singleton, mul_one] using (notMem_list.mp h).2.le
  have hsub : (lightDetours G L v x).filter (fun p => p.1 = z ∨ p.2 = z) ⊆ A ∪ B := by
    rintro ⟨a, b⟩ h
    obtain ⟨hm, he⟩ := mem_filter.mp h
    have hp := mem_lightDetours.mp hm
    rcases he with he | he
    · change a = z at he; subst a
      apply mem_union_left
      simpa only [A, if_neg hp.not_left, mem_product, mem_singleton, mem_inter, N, mem_neighborFinset,
        true_and] using And.intro hp.right.symm hp.middle
    · change b = z at he; subst b
      apply mem_union_right
      simpa only [B, if_neg hp.not_right, mem_product, mem_singleton, mem_inter, N, mem_neighborFinset,
        and_true] using And.intro hp.left hp.middle.symm
  have hn := (card_le_card hsub).trans (card_union_le A B)
  have hr : (((lightDetours G L v x).filter fun p => p.1 = z ∨ p.2 = z).card : ℝ) ≤ A.card + B.card := by
    exact_mod_cast hn
  linarith

/-- At a fixed oriented nondeep spine there are at most `4TL` labelled
acceptable two-light detours. No assumption on triangles is used. -/
theorem lightDetours_le (hn : ¬ HasBook G T v x) (hvx : G.Adj v x) (hL : 0 ≤ L) :
    ((lightDetours G L v x).card : ℝ) ≤ 4*T*L := by
  obtain ⟨S, hS, hit⟩ := exists_spine_cover hn hvx
  let D := lightDetours G L v x
  let E (z : V) := D.filter fun p => p.1 = z ∨ p.2 = z
  have hsub : D ⊆ S.biUnion E := by
    intro p hm
    have hp := mem_lightDetours.mp hm
    rcases hit _ _ hp.left hp.middle hp.right (notMem_list.mp hp.not_left).1
        (notMem_list.mp hp.not_right).1 with ha | hb
    · exact mem_biUnion.mpr ⟨_, ha, mem_filter.mpr ⟨hm, Or.inl rfl⟩⟩
    · exact mem_biUnion.mpr ⟨_, hb, mem_filter.mpr ⟨hm, Or.inr rfl⟩⟩
  have hh : (D.card : ℝ) ≤ ∑ z ∈ S, ((E z).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  calc
    (D.card:ℝ) ≤ _ := hh
    _ ≤ ∑ _z ∈ S, 2*L := sum_le_sum fun z _ => lightDetours_through_le G hL v x z
    _ = (S.card : ℝ) * (2*L) := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ (2*(T:ℝ)) * (2*L) := mul_le_mul_of_nonneg_right (by exact_mod_cast hS.le) (by positivity)
    _ = _ := by ring

/-- Transpose an arbitrary family of wedges based at `v`: `w` is the other
endpoint and `x` the middle vertex. -/
theorem sum_codeg_on (G : SimpleGraph V) (v : V) (S : Finset V) :
    (∑ w ∈ S, codeg G v w) = ∑ x ∈ N G v, ((N G x ∩ S).card : ℝ) := by
  have above (w : V) : (N G v).bipartiteAbove G.Adj w = N G v ∩ N G w := by
    ext z; simp only [mem_bipartiteAbove, mem_inter, N, mem_neighborFinset]
  have below (x : V) : S.bipartiteBelow G.Adj x = N G x ∩ S := by
    ext w; simp only [mem_bipartiteBelow, mem_inter, N, mem_neighborFinset]
    exact ⟨fun h => ⟨h.2.symm, h.1⟩, fun h => ⟨h.2, h.1.symm⟩⟩
  have hn := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj (s := S) (t := N G v)
  simp only [above, below] at hn
  exact_mod_cast hn

private theorem flag_mates_cast_le (hG : (book (Fin T)).Free G) (hL : 2*(T:ℝ)+2 ≤ L)
    (hvx : G.Adj v x) : ((N G x ∩ mates G L v).card : ℝ) ≤ ((T-1 : ℕ) : ℝ) := by
  have h := flag_mates_lt hG hL hvx
  exact_mod_cast (show (N G x ∩ mates G L v).card ≤ T-1 by omega)

/-- Total heavy off-diagonal codegree at any vertex. -/
theorem sum_mates_codeg_le (hG : (book (Fin T)).Free G) (hL : 2*(T:ℝ)+2 ≤ L) (v : V) :
    (∑ w ∈ mates G L v, codeg G v w) ≤ ((T-1:ℕ):ℝ)*d G v := by
  rw [sum_codeg_on]
  calc
    _ ≤ ∑ _x ∈ N G v, ((T-1:ℕ):ℝ) := sum_le_sum fun x hx =>
      flag_mates_cast_le hG hL ((G.mem_neighborFinset _ _).mp hx)
    _ = _ := by simp only [sum_const, nsmul_eq_mul, d]; ring

/-- Size of the noncentral part of a palette, without division. -/
theorem mates_card_mul_le (hG : (book (Fin T)).Free G) (hL : 2*(T:ℝ)+2 ≤ L) (v : V) :
    ((mates G L v).card:ℝ)*L ≤ ((T-1:ℕ):ℝ)*d G v := by
  calc
    _ = ∑ _w ∈ mates G L v, L := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ ∑ w ∈ mates G L v, codeg G v w := sum_le_sum fun _ hw => (mem_mates.mp hw).2
    _ ≤ _ := sum_mates_codeg_le hG hL v

/-- Forward palette size, including the centre. -/
theorem list_card_le (hG : (book (Fin T)).Free G) (hL : 2*(T:ℝ)+2 ≤ L) (v : V) :
    ((list G L v).card:ℝ) ≤ 1 + ((T-1:ℕ):ℝ)*d G v/L := by
  have hpos : 0 < L := by linarith [show 0 ≤ (T:ℝ) by positivity]
  have hc : ((mates G L v).card : ℝ) + 1 = ((list G L v).card : ℝ) := by
    exact_mod_cast card_erase_add_one (self_mem_list G L v)
  linarith only [hc, (le_div_iff₀ hpos).2 (mates_card_mul_le hG hL v)]

/-- The reverse palette through `v` is *exactly* its forward palette. -/
theorem inverse_list_eq (G : SimpleGraph V) (L : ℝ) (v : V) :
    univ.filter (fun w => v ∈ list G L w) = list G L v := by
  ext w; simpa only [mem_filter, mem_univ, true_and] using (list_symm (G := G) (L := L) (w := v) (v := w))

theorem inverse_list_card_le (hG : (book (Fin T)).Free G) (hL : 2*(T:ℝ)+2 ≤ L) (v : V) :
    ((univ.filter fun w => v ∈ list G L w).card:ℝ) ≤ 1 + ((T-1:ℕ):ℝ)*d G v/L := by
  rw [inverse_list_eq]; exact list_card_le hG hL v

private lemma sum_flag_const (G : SimpleGraph V) (C : ℝ) :
    (∑ v, ∑ _x ∈ N G v, C) = C*flags G := by
  simp only [sum_const, nsmul_eq_mul, flags, d, mul_sum]; exact sum_congr rfl fun _ _ => mul_comm ..

/-- The trace of all wedges with distinct heavy endpoints is at most
`(T-1) * flags` (ordered wedges and directed flags). -/
theorem heavy_wedges_le (hG : (book (Fin T)).Free G) (hL : 2*(T:ℝ)+2 ≤ L) :
    (∑ v, ∑ x ∈ N G v, ((N G v ∩ mates G L x).card : ℝ)) ≤ ((T-1:ℕ):ℝ)*flags G := by
  rw [← sum_flag_const]
  exact sum_le_sum fun v _ => sum_le_sum fun x hx =>
    flag_mates_cast_le hG hL ((G.mem_neighborFinset _ _).mp hx).symm

/-- Precisely the inner filtered set from `Stab.bad`. -/
noncomputable abbrev badAt (G : SimpleGraph V) (L : ℝ) (v x : V) : Finset V :=
  (N G v).filter fun y => x ≠ y ∧ ¬ N G x ∩ N G y ⊆ list G L v

/-- Charge a bad wedge `x-v-y` to a heavy endpoint pair or to the first
coordinate of a labelled two-light detour `v-y-w-x`. -/
theorem badAt_subset (G : SimpleGraph V) (L : ℝ) (v x : V) :
    badAt G L v x ⊆ (N G v ∩ mates G L x) ∪ (lightDetours G L v x).image Prod.fst := by
  intro y h
  obtain ⟨hy, hxy, hn⟩ := mem_filter.mp h
  by_cases hl : y ∈ list G L x
  · exact mem_union_left _ (mem_inter.mpr ⟨hy, mem_erase.mpr ⟨hxy.symm, hl⟩⟩)
  · obtain ⟨w, hw, hwv⟩ := Finset.not_subset.mp hn
    obtain ⟨hxw, hyw⟩ := mem_inter.mp hw
    exact mem_union_right _ (mem_image.mpr ⟨(y,w), mem_lightDetours.mpr
      ⟨(G.mem_neighborFinset _ _).mp hy, (G.mem_neighborFinset _ _).mp hyw,
        ((G.mem_neighborFinset _ _).mp hxw).symm, hl, hwv⟩, rfl⟩)

/-- Finite per-flag bound on precisely the summand defining `bad`. -/
theorem badAt_le (hG : (book (Fin T)).Free G) (hL : 2*(T:ℝ)+2 ≤ L) (hvx : G.Adj v x) :
    ((badAt G L v x).card : ℝ) ≤ ((T-1:ℕ):ℝ) + 4*T*L := by
  have hn := ((card_le_card (badAt_subset G L v x)).trans (card_union_le ..)).trans
    (Nat.add_le_add_left card_image_le _)
  have hr : ((badAt G L v x).card:ℝ) ≤ (N G v ∩ mates G L x).card + (lightDetours G L v x).card := by
    exact_mod_cast hn
  exact hr.trans (add_le_add (flag_mates_cast_le hG hL hvx.symm)
    (lightDetours_le (free_iff_no_hasBook.mp hG v x) hvx (by linarith [show 0 ≤ (T:ℝ) by positivity])))

/-- Count *all* ordered violations of the containment, using the exact f-68
`bad`, not an edge count or a square count in a bipartite double cover. -/
theorem bad_le_sharp (hG : (book (Fin T)).Free G) (hL : 2*(T:ℝ)+2 ≤ L) :
    bad G (list G L) ≤ (((T-1:ℕ):ℝ) + 4*T*L)*flags G := by
  rw [← sum_flag_const]
  exact sum_le_sum fun v _ => sum_le_sum fun x hx => badAt_le hG hL ((G.mem_neighborFinset _ _).mp hx)

/-- Convenient factored count, with no hidden constant. -/
theorem bad_le (hG : (book (Fin T)).Free G) (hL : 2*(T:ℝ)+2 ≤ L) :
    bad G (list G L) ≤ 4*T*flags G*(L+1) := by
  have h₁ : ((T-1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T 1
  have h₂ : ((T-1:ℕ):ℝ) + 4*T*L ≤ 4*T*(L+1) := by linarith [show 0 ≤ (T:ℝ) by positivity]
  calc
    _ ≤ _ := bad_le_sharp hG hL
    _ ≤ 4*T*(L+1)*flags G := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = _ := by ring

/-- Including the diagonal, the total listed codegree at `v` costs at most
`T*d(v)`. -/
theorem sum_list_codeg_le (hG : (book (Fin T)).Free G) (hL : 2*(T:ℝ)+2 ≤ L) (v : V) :
    (∑ w ∈ list G L v, codeg G v w) ≤ (T:ℝ)*d G v := by
  rw [sum_codeg_on]
  calc
    _ ≤ ∑ _x ∈ N G v, (T:ℝ) := sum_le_sum fun x hx => a_le hG hL ((G.mem_neighborFinset _ _).mp hx)
    _ = _ := by simp only [sum_const, nsmul_eq_mul, d]; ring

/-- Exact second-moment identity, counting all ordered wedges including
backtracking. -/
theorem sum_sum_codeg (G : SimpleGraph V) : (∑ v, ∑ w, codeg G v w) = ∑ v, d G v ^ 2 := by
  have above (v : V) : univ.bipartiteAbove G.Adj v = N G v := by ext w; simp [N]
  have below (v : V) : univ.bipartiteBelow G.Adj v = N G v := by
    ext w; simp only [mem_bipartiteBelow, mem_univ, true_and, N, mem_neighborFinset]; exact G.adj_comm _ _
  calc
    (∑ v, ∑ w, codeg G v w) = ∑ v, ∑ x ∈ N G v, d G x := by
      apply sum_congr rfl; intro v _; simpa only [inter_univ, d] using sum_codeg_on G v univ
    _ = ∑ v, d G v ^ 2 := by
      simpa only [above, below, sum_const, nsmul_eq_mul, d, sq] using
        sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow G.Adj (s := univ) (t := univ) (fun _ x => d G x)

/-- Count off-list endpoints trivially and transpose the remaining wedges.
Specializing this at the smallest allowed threshold eliminates `L` entirely. -/
theorem degree_sq_le_threshold (hG : (book (Fin T)).Free G) (hL : 2*(T:ℝ)+2 ≤ L) :
    (∑ v, d G v ^ 2) ≤ L*(nr V)^2 + T*flags G := by
  have h₀ : 0 ≤ L := by linarith [show 0 ≤ (T:ℝ) by positivity]
  have off (v : V) : (∑ w ∈ univ \ list G L v, codeg G v w) ≤ nr V * L := by
    calc
      _ ≤ ∑ _w ∈ univ \ list G L v, L := sum_le_sum (fun _ hw =>
        (notMem_list.mp (mem_sdiff.mp hw).2).2.le)
      _ = ((univ \ list G L v).card:ℝ)*L := by simp only [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (univ \ list G L v).card_le_univ) h₀
  rw [← sum_sum_codeg]
  calc
    _ ≤ ∑ v, (nr V * L + (T:ℝ)*d G v) := by
      apply sum_le_sum; intro v _
      rw [← sum_sdiff (subset_univ (list G L v))]; exact add_le_add (off v) (sum_list_codeg_le hG hL v)
    _ = _ := by simp only [sum_add_distrib, flags, nr, sum_const, nsmul_eq_mul, card_univ, mul_sum]; ring

/-- A trivial universal flag bound, with exactly the conventions of `Stab`. -/
theorem flags_le_order_sq (G : SimpleGraph V) : flags G ≤ (nr V)^2 := by
  calc
    (∑ v, d G v) ≤ ∑ _v : V, nr V := sum_le_sum (fun v _ => by exact_mod_cast (N G v).card_le_univ)
    _ = _ := by simp only [nr, sum_const, nsmul_eq_mul, card_univ, sq]

/-- Uniform degree-square bound for every ordinary `T`-book-free graph: no
choice of the growing list threshold and no degree cutoff are necessary. -/
theorem degree_sq_le (hG : (book (Fin T)).Free G) :
    (∑ v, d G v ^ 2) ≤ (3*(T:ℝ)+2)*(nr V)^2 := by
  calc
    _ ≤ _ := degree_sq_le_threshold (L := 2*(T:ℝ)+2) hG le_rfl
    _ ≤ (2*(T:ℝ)+2)*(nr V)^2 + T*(nr V)^2 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (flags_le_order_sq G) (show 0 ≤ (T:ℝ) by positivity))
    _ = _ := by ring

theorem flags_eq_twice_card_edges (G : SimpleGraph V) : flags G = 2*(G.edgeFinset.card : ℝ) := by
  have hn : (∑ v, (N G v).card) = 2*G.edgeFinset.card := by
    simpa only [N, card_neighborFinset_eq_degree] using G.sum_degrees_eq_twice_card_edges
  exact_mod_cast hn

/-- Explicit all-order extremal estimate, including the empty vertex type. -/
theorem flags_le (hG : (book (Fin T)).Free G) : flags G ≤ Real.sqrt (3*(T:ℝ)+2)*nr V*Real.sqrt (nr V) := by
  have hcs : (flags G)^2 ≤ (nr V) * ∑ v, d G v ^ 2 := by
    simpa only [flags, nr, card_univ] using sq_sum_le_card_mul_sum_sq (s := univ) (f := d G)
  have hr : (Real.sqrt (3*(T:ℝ)+2)*nr V*Real.sqrt (nr V))^2 = nr V*((3*(T:ℝ)+2)*(nr V)^2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [hr]
  exact hcs.trans (mul_le_mul_of_nonneg_left (degree_sq_le hG) (by positivity))

/-- In terms of ordinary unoriented edges. -/
theorem card_edges_le (hG : (book (Fin T)).Free G) :
    (G.edgeFinset.card : ℝ) ≤ Real.sqrt (3*(T:ℝ)+2)/2*nr V*Real.sqrt (nr V) := by
  linarith only [flags_le hG, flags_eq_twice_card_edges G]

/-- A light detour at an actual flag is a genuine square on four distinct
vertices in this ordinary graph. -/
theorem LightPage.nodup {a b : V} (hp : LightPage G L v x a b) (hvx : G.Adj v x) :
    [v, a, b, x].Nodup := by
  simp [hp.left.ne, hp.middle.ne, hp.right.ne, hvx.ne, (notMem_list.mp hp.not_left).1,
    (notMem_list.mp hp.not_right).1.symm]

theorem LightPage.light_diagonals {a b : V} (hp : LightPage G L v x a b) :
    codeg G x a < L ∧ codeg G v b < L :=
  ⟨(notMem_list.mp hp.not_left).2, (notMem_list.mp hp.not_right).2⟩

/-- Clean nonbacktracking wedges satisfy the pointwise containment estimate. -/
theorem clean_codeg_le_a (hv : G.Adj v y) (hxy : x ≠ y) (hc : y ∉ badAt G L v x) :
    codeg G x y ≤ a G (list G L) v x := by
  have hs : N G x ∩ N G y ⊆ list G L v := by
    by_contra hn; exact hc (mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hv, hxy, hn⟩)
  exact_mod_cast card_le_card (subset_inter inter_subset_left hs)

/-- Edge deletion cannot create a new listed vertex at the same threshold. -/
theorem list_mono {H : SimpleGraph V} (hGH : G ≤ H) (L : ℝ) (v : V) :
    list G L v ⊆ list H L v := by
  have hN (w : V) : N G w ⊆ N H w := fun _ h =>
    (H.mem_neighborFinset _ _).mpr (hGH ((G.mem_neighborFinset _ _).mp h))
  intro w hw
  refine mem_list.mpr ((mem_list.mp hw).imp id fun h => h.trans ?_)
  exact_mod_cast card_le_card (inter_subset_inter (hN v) (hN w))

/-- Recomputing the palettes after taking a subgraph only decreases the
flag capacities, regardless of whether the flag survives. -/
theorem a_list_mono {H : SimpleGraph V} (hGH : G ≤ H) (L : ℝ) (v x : V) :
    a G (list G L) v x ≤ a H (list H L) v x := by
  have hN : N G x ⊆ N H x := fun _ h =>
    (H.mem_neighborFinset _ _).mpr (hGH ((G.mem_neighborFinset _ _).mp h))
  exact_mod_cast card_le_card (inter_subset_inter hN (list_mono hGH L v))

/-- Bridge to the stability suite: the caller supplies its sharper two-sided
cap and chooses scales placing the explicit error inside `ζ*n²`. -/
theorem caps_of_sum_le {R D ζ : ℝ} (hG : (book (Fin T)).Free G) (hL : 2*(T:ℝ)+2 ≤ L)
    (hD : L ≤ D/2) (hcap : ∀ v x, G.Adj v x → a G (list G L) v x + a G (list G L) x v ≤ 2*R)
    (hbad : 4*T*flags G*(L+1) ≤ ζ*(nr V)^2) : Caps G (list G L) R D ζ where
  self_mem := self_mem_list G L
  heavy := fun _ _ h => mem_list.mpr (.inr (hD.trans h))
  sum_le := hcap
  bad_le := (bad_le hG hL).trans hbad

end Erdos713.FanBook
