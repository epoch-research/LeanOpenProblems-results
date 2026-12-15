import Submission.FiniteRamsey

/-!
# A restriction on two-colour stepping up

Suppose the vertices are leaves of a complete binary tree. A triple of distinct
leaves determines two branching nodes: its top split and the split of the two
leaves in the same child. If the colour is any function of these nodes, then
the product of the two monochromatic clique numbers exceeds the height.
The function may depend on the actual nodes, not just their levels.
-/

namespace Erdos564

variable {α : Type} [DecidableEq α]

/-- Inside `A`, the colour of a pair with an outsider in `B` is given by `p`. -/
def Sees (c p : Finset α → Bool) (A B : Finset α) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ z ∈ B, c {x, y, z} = p {x, y}

/-- A complete binary tree of height `h` on leaves `S`, with a triple colouring
`c` determined by the two splitting nodes. `F` records additional pair colourings
required to be determined by the split of the pair. Start with `F = ∅`. -/
inductive SplitTree (c : Finset α → Bool) : Set (Finset α → Bool) → ℕ → Finset α → Prop
  | leaf (F) (x : α) : SplitTree c F 0 {x}
  | fork {F : Set (Finset α → Bool)} {h : ℕ} {A B : Finset α} {p q : Finset α → Bool}
      (disj : Disjoint A B)
      (cross : ∀ g ∈ F, ∃ b, ∀ x ∈ A, ∀ y ∈ B, g {x,y} = b)
      (left : Sees c p A B) (right : Sees c q B A)
      (a : SplitTree c (insert p F) h A) (b : SplitTree c (insert q F) h B) :
      SplitTree c F (h+1) (A ∪ B)

namespace SplitTree

variable {c f : Finset α → Bool} {F : Set (Finset α → Bool)} {S : Finset α} {h : ℕ}

private theorem weaken (t : SplitTree c F h S) {G : Set (Finset α → Bool)} (hg : G ⊆ F) :
    SplitTree c G h S := by
  induction t generalizing G with
  | leaf _ x => exact .leaf _ x
  | fork hd hc hl hr _ _ ia ib =>
    exact .fork hd (fun g h => hc g (hg h)) hl hr (ia (Set.insert_subset_insert hg))
      (ib (Set.insert_subset_insert hg))

private theorem truncate (t : SplitTree c F h S) (i : ℕ) (hi : i ≤ h) :
    ∃ T ⊆ S, SplitTree c F i T := by
  induction t with
  | leaf _ x =>
    obtain rfl : i = 0 := by omega
    exact ⟨_, Finset.Subset.refl _, .leaf _ x⟩
  | @fork F h A B p q hd hc hl hr ta tb ia _ =>
    by_cases he : i = h + 1
    · subst i
      exact ⟨_, Finset.Subset.refl _, .fork hd hc hl hr ta tb⟩
    · obtain ⟨T, ht, t'⟩ := ia (by omega)
      exact ⟨T, ht.trans Finset.subset_union_left, t'.weaken (Set.subset_insert _ _)⟩

private def Has (c f : Finset α → Bool) (F : Set (Finset α → Bool))
    (S : Finset α) (b : Bool) (i : ℕ) : Prop :=
  ∃ T ⊆ S, SplitTree c F i T ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → f {x,y} = b

private theorem Has.sub {A : Finset α} {G : Set (Finset α → Bool)} {b : Bool}
    (u : Has c f G A b h) (ha : A ⊆ S) (hg : F ⊆ G) {i : ℕ} (hi : i ≤ h) :
    Has c f F S b i := by
  obtain ⟨T, ht, t, hf⟩ := u
  obtain ⟨V, hv, v⟩ := t.truncate i hi
  exact ⟨V, hv.trans (ht.trans ha), v.weaken hg,
    fun x hx y hy => hf x (hv hx) y (hv hy)⟩

private theorem join {A B : Finset α} {p q : Finset α → Bool} {b : Bool} {i j : ℕ}
    (hd : Disjoint A B) (hc : ∀ g ∈ F, ∃ d, ∀ x ∈ A, ∀ y ∈ B, g {x,y} = d)
    (hl : Sees c p A B) (hr : Sees c q B A)
    (hf : ∀ x ∈ A, ∀ y ∈ B, f {x,y} = b)
    (ha : Has c f (insert p F) A b i) (hb : Has c f (insert q F) B b j) :
    Has c f F (A ∪ B) b (min i j + 1) := by
  obtain ⟨U, hu, tu, hfu⟩ := ha.sub (Finset.Subset.refl A) (Set.Subset.refl _) (min_le_left i j)
  obtain ⟨V, hv, tv, hfv⟩ := hb.sub (Finset.Subset.refl B) (Set.Subset.refl _) (min_le_right i j)
  refine ⟨U ∪ V, Finset.union_subset_union hu hv, .fork (Disjoint.mono hu hv hd) ?_ ?_ ?_ tu tv, ?_⟩
  · intro g hg
    obtain ⟨d, gd⟩ := hc g hg
    exact ⟨d, fun x hx y hy => gd x (hu hx) y (hv hy)⟩
  · exact fun x hx y hy n z hz => hl x (hu hx) y (hu hy) n z (hv hz)
  · exact fun x hx y hy n z hz => hr x (hv hx) y (hv hy) n z (hu hz)
  · intro x hx y hy n
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact hfu x hx y hy n
    · exact hf x (hu hx) y (hv hy)
    · rw [Finset.pair_comm]
      exact hf y (hu hy) x (hv hx)
    · exact hfv x hx y hy n

/-- Prune an observer's two colours. Keep a tree of each colour, with the
sum of their heights at least the starting height. -/
private theorem prune (t : SplitTree c F h S) (hf : f ∈ F) :
    ∃ i j, i + j = h ∧ Has c f F S false i ∧ Has c f F S true j := by
  induction t with
  | leaf F x =>
    have u (b) : Has c f F {x} b 0 := by
      refine ⟨_, Finset.Subset.refl _, .leaf _ x, ?_⟩
      simp
    exact ⟨0, 0, rfl, u _, u _⟩
  | @fork F h A B p q hd hc hl hr _ _ ia ib =>
    obtain ⟨i, j, hij, ai, aj⟩ := ia (Set.mem_insert_of_mem _ hf)
    obtain ⟨k, l, hkl, bk, bl⟩ := ib (Set.mem_insert_of_mem _ hf)
    have h1 : Has c f F (A ∪ B) false (max i k) := by
      rcases le_total i k with h | h
      · exact bk.sub Finset.subset_union_right (Set.subset_insert _ _) (max_le h le_rfl)
      · exact ai.sub Finset.subset_union_left (Set.subset_insert _ _) (max_le le_rfl h)
    have h2 : Has c f F (A ∪ B) true (max j l) := by
      rcases le_total j l with h | h
      · exact bl.sub Finset.subset_union_right (Set.subset_insert _ _) (max_le h le_rfl)
      · exact aj.sub Finset.subset_union_left (Set.subset_insert _ _) (max_le le_rfl h)
    obtain ⟨b, hb⟩ := hc _ hf
    cases b
    · exact ⟨_, _, by omega, join hd hc hl hr hb ai bk, h2⟩
    · exact ⟨_, _, by omega, h1, join hd hc hl hr hb aj bl⟩

private def Clique (c : Finset α → Bool) (b : Bool) (S : Finset α) : Prop :=
  ∀ e ⊆ S, e.card = 3 → c e = b

omit [DecidableEq α] in
private theorem max_clique (c : Finset α → Bool) (b : Bool) (S : Finset α) :
    ∃ T ⊆ S, Clique c b T ∧ ∀ U ⊆ S, Clique c b U → U.card ≤ T.card := by
  classical
  let C := S.powerset.filter (Clique c b)
  have hc : C.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro e he h3
    have hc := Finset.card_le_card he
    simp [h3] at hc
  obtain ⟨T, ht, hT⟩ := Finset.exists_max_image C Finset.card hc
  obtain ⟨h, h'⟩ := Finset.mem_filter.mp ht
  exact ⟨T, Finset.mem_powerset.mp h, h', fun U hu hu' =>
    hT U (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hu, hu'⟩)⟩

private theorem merge {A B U V : Finset α} {p q : Finset α → Bool} {b : Bool}
    (hl : Sees c p A B) (hr : Sees c q B A)
    (hu : U ⊆ A) (hv : V ⊆ B) (cu : Clique c b U) (cv : Clique c b V)
    (pu : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → p {x,y} = b)
    (qv : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → q {x,y} = b) :
    Clique c b (U ∪ V) := by
  have l (x) (hx : x ∈ U) (y) (hy : y ∈ U) (z) (hz : z ∈ V) (n : x ≠ y) :
      c {x, y, z} = b := (hl x (hu hx) y (hu hy) n z (hv hz)).trans (pu _ hx _ hy n)
  have r (x) (hx : x ∈ V) (y) (hy : y ∈ V) (z) (hz : z ∈ U) (n : x ≠ y) :
      c {x, y, z} = b := (hr x (hv hx) y (hv hy) n z (hu hz)).trans (qv _ hx _ hy n)
  intro e he h3
  obtain ⟨x, y, z, nxy, nxz, nyz, rfl⟩ := Finset.card_eq_three.mp h3
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_union] at he
  rcases he with ⟨hx|hx, hy|hy, hz|hz⟩
  · exact cu {x, y, z}
      (by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, hx, hy, hz, and_self]) h3
  · exact l _ hx _ hy _ hz nxy
  · rw [Finset.pair_comm y z]; exact l _ hx _ hz _ hy nxz
  · rw [Finset.insert_comm, Finset.pair_comm x z]; exact r _ hy _ hz _ hx nyz
  · rw [Finset.insert_comm, Finset.pair_comm x z]; exact l _ hy _ hz _ hx nyz
  · rw [Finset.pair_comm y z]; exact r _ hx _ hz _ hy nxz
  · exact r _ hx _ hy _ hz nxy
  · exact cv {x, y, z}
      (by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, hx, hy, hz, and_self]) h3

private def Bound (c : Finset α → Bool) (S : Finset α) (b : Bool) (m : ℕ) : Prop :=
  ∀ T ⊆ S, Clique c b T → T.card ≤ m

omit [DecidableEq α] in
private theorem Bound.sub {b : Bool} {m : ℕ} {T : Finset α}
    (u : Bound c S b m) (ht : T ⊆ S) : Bound c T b m :=
  fun A ha => u A (ha.trans ht)

private theorem split_bound {A B : Finset α} {p q : Finset α → Bool}
    {b : Bool} {m i j : ℕ} {G : Set (Finset α → Bool)}
    (hd : Disjoint A B) (hl : Sees c p A B) (hr : Sees c q B A)
    (ua : Has c p F A b i) (ub : Has c q G B b j)
    (hmax : Bound c (A ∪ B) b m) :
    ∃ U ⊆ A, ∃ V ⊆ B, ∃ a d : ℕ, a + d ≤ m ∧ SplitTree c F i U ∧ SplitTree c G j V ∧
      Bound c U b a ∧ Bound c V b d := by
  obtain ⟨U, hu, tu, pu⟩ := ua
  obtain ⟨V, hv, tv, qv⟩ := ub
  obtain ⟨W, hw, cw, bw⟩ := max_clique c b U
  obtain ⟨Z, hz, cz, bz⟩ := max_clique c b V
  refine ⟨U, hu, V, hv, _, _, ?_, tu, tv, bw, bz⟩
  have wa := hw.trans hu
  have zb := hz.trans hv
  rw [← Finset.card_union_of_disjoint (Disjoint.mono wa zb hd)]
  exact hmax _ (Finset.union_subset_union wa zb) (merge hl hr wa zb cw cz
    (fun x hx y hy => pu _ (hw hx) _ (hw hy)) (fun x hx y hy => qv _ (hz hx) _ (hz hy)))

private theorem height (t : SplitTree c F h S) {m n : ℕ}
    (h0 : Bound c S false m) (h1 : Bound c S true n) : h + 1 ≤ m * n := by
  induction h using Nat.strong_induction_on generalizing F S m n with
  | h h ih =>
    cases t with
    | leaf F x =>
      have u (b) : Clique c b {x} := by
        intro e he h3
        have hh := Finset.card_le_card he
        rw [Finset.card_singleton, h3] at hh
        omega
      have a := h0 _ (Finset.Subset.refl _) (u _)
      have b := h1 _ (Finset.Subset.refl _) (u _)
      rw [Finset.card_singleton] at a b
      exact Nat.mul_pos a b
    | @fork F h A B p q hd _ hl hr ta tb =>
      obtain ⟨i, j, hij, ai, aj⟩ := ta.prune (Set.mem_insert _ _)
      obtain ⟨k, l, hkl, bk, bl⟩ := tb.prune (Set.mem_insert _ _)
      obtain ⟨U, hu, V, hv, u, v, huv, tu, tv, bu, bv⟩ := split_bound hd hl hr ai bk h0
      obtain ⟨W, hw, Z, hz, w, z, hwz, tw, tz, bw, bz⟩ := split_bound hd hl hr aj bl h1
      have Ui := ih i (by omega) tu bu (h1.sub (hu.trans Finset.subset_union_left))
      have Vk := ih k (by omega) tv bv (h1.sub (hv.trans Finset.subset_union_right))
      have Wj := ih j (by omega) tw (h0.sub (hw.trans Finset.subset_union_left)) bw
      have Zl := ih l (by omega) tz (h0.sub (hz.trans Finset.subset_union_right)) bz
      have a := Nat.mul_le_mul_right n huv
      have b := Nat.mul_le_mul_left m hwz
      rw [Nat.add_mul] at a
      rw [Nat.mul_add] at b
      omega

/-- A two-split-node colouring on a binary tree of height at least `(n−1)²`
necessarily has a monochromatic `n`-set. -/
theorem exists_mono (t : SplitTree c F h S) {n : ℕ} (hn : (n-1)^2 ≤ h) :
    ∃ T ⊆ S, T.card = n ∧ ∃ b : Bool, ∀ e ⊆ T, e.card = 3 → c e = b := by
  by_contra he
  have u (b : Bool) : Bound c S b (n-1) := by
    intro T ht hc
    by_contra hh
    obtain ⟨V, hv, hvn⟩ := Finset.exists_subset_card_eq (show n ≤ T.card by omega)
    exact he ⟨V, hv.trans ht, hvn, b, fun e he' => hc _ (he'.trans hv)⟩
  have hh := t.height (u _) (u _)
  rw [sq] at hn
  omega

open Filter

/-- At the host sizes in `finite_iff`, no fixed linear bound on the size of
a monochromatic set can be attained by a two-split-node construction. -/
theorem eventually_mono (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ c : Finset (Fin (2 ^ 2 ^ k)) → Bool,
    SplitTree c ∅ (2 ^ k) Finset.univ →
      ∃ T : Finset (Fin (2 ^ 2 ^ k)), T.card = d * k ∧
        ∃ b : Bool, ∀ e ⊆ T, e.card = 3 → c e = b := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)).const_mul
    ((d : ℝ) ^ 2)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with k hk
  intro c t
  have h : (d * k)^2 ≤ 2 ^ k := by
    change (d : ℝ)^2 * ((k : ℝ)^2 / 2^k) < 1 at hk
    rw [← mul_div_assoc, ← mul_pow, div_lt_iff₀ (by positivity), one_mul] at hk
    exact_mod_cast hk.le
  obtain ⟨T, -, he, hb⟩ := t.exists_mono (n := d * k)
    (le_trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _) h)
  exact ⟨T, he, hb⟩

/-- Even an arbitrary perturbation of a split colouring cannot remove all
monochromatic `n`-sets unless its changed triples contain a large matching. -/
theorem changes_matching (t : SplitTree c F h S) (g : Finset α → Bool) {n : ℕ}
    (bad : ∀ U ⊆ S, U.card = n → ∀ b : Bool, ∃ e ⊆ U, e.card = 3 ∧ g e ≠ b)
    (k : ℕ) (hk : (n-1)^2 + k ≤ h) :
    ∃ D : Finset (Finset α), D.card = 2^k ∧
      (∀ e ∈ D, e ⊆ S ∧ e.card = 3 ∧ g e ≠ c e) ∧
      ∀ e ∈ D, ∀ f ∈ D, e ≠ f → Disjoint e f := by
  induction k generalizing h S F with
  | zero =>
    obtain ⟨U, hu, hn, b, hb⟩ := t.exists_mono (n := n) hk
    obtain ⟨e, he, h3, ne⟩ := bad U hu hn b
    have hh : g e ≠ c e := by rw [hb e he h3]; exact ne
    exact ⟨{e}, by simp, by simpa only [Finset.mem_singleton, forall_eq] using
      (show e ⊆ S ∧ e.card = 3 ∧ g e ≠ c e from ⟨he.trans hu, h3, hh⟩), by simp⟩
  | succ k ih =>
    cases t with
    | leaf => omega
    | @fork F h A B p q hd _ _ _ ta tb =>
      obtain ⟨X, hx, ax, dx⟩ := ih ta (fun U hu => bad U (hu.trans Finset.subset_union_left)) (by omega)
      obtain ⟨Y, hy, ay, dy⟩ := ih tb (fun U hu => bad U (hu.trans Finset.subset_union_right)) (by omega)
      have cross (e) (he : e ∈ X) (f) (hf : f ∈ Y) : Disjoint e f :=
        Disjoint.mono (ax e he).1 (ay f hf).1 hd
      have d : Disjoint X Y := by
        refine Finset.disjoint_left.mpr ?_
        intro e he hf
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < e.card by rw [(ax e he).2.1]; decide)
        exact Finset.disjoint_left.mp (cross e he e hf) hv hv
      refine ⟨X ∪ Y, by rw [Finset.card_union_of_disjoint d, hx, hy, pow_succ, mul_two], ?_, ?_⟩
      · intro e he
        rcases Finset.mem_union.mp he with he | he
        · exact ⟨(ax e he).1.trans Finset.subset_union_left, (ax e he).2⟩
        · exact ⟨(ay e he).1.trans Finset.subset_union_right, (ay e he).2⟩
      · intro e he f hf ne
        rcases Finset.mem_union.mp he with he | he <;> rcases Finset.mem_union.mp hf with hf | hf
        · exact dx e he f hf ne
        · exact cross e he f hf
        · exact (cross f hf e he).symm
        · exact dy e he f hf ne

end SplitTree
end Erdos564
