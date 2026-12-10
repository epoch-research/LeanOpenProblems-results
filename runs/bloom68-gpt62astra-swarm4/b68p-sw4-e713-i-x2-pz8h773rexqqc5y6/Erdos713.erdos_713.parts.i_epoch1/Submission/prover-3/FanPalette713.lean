import Submission.FanGuest713

/-!
# A bounded-palette obstruction for the ordinary fan-and-book guest

A list need not be a block. Different lists may overlap, the host is not
assumed bipartite, and the only edges used between two neighboring palettes
are the two specified stars. We count ordered pairs (including both
orientations if both are rich).
-/

namespace Erdos713.FanPalette
open Finset SimpleGraph Function Erdos713.FanGuest Erdos713.Wire
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Number of slots in `x`'s list seen by `y`. -/
noncomputable def star (G : SimpleGraph V) (L : V → Finset V) (x y : V) : ℕ :=
  (G.neighborFinset y ∩ L x).card

/-- The rich *ordered* edges, with natural-number thresholds. -/
noncomputable def richPairs (G : SimpleGraph V) (L : V → Finset V) (k m t : ℕ) : Finset (V × V) :=
  univ.filter fun p => G.Adj p.1 p.2 ∧ Fintype.card (AP k m) ≤ star G L p.1 p.2 ∧
    t ≤ star G L p.1 p.2 + star G L p.2 p.1 - 2

@[simp] theorem mem_richPairs {G : SimpleGraph V} {L : V → Finset V} {x y : V} {k m t : ℕ} :
    (x,y) ∈ richPairs G L k m t ↔ G.Adj x y ∧ Fintype.card (AP k m) ≤ star G L x y ∧
      t ≤ star G L x y + star G L y x - 2 := by simp only [richPairs, mem_filter, mem_univ, true_and]

/- ## Finding a disjoint bipartite core in a directed color class -/

private noncomputable def mass (E : Finset (V × V)) (s u : Finset V) : ℕ :=
  ((s ×ˢ u).filter fun p => p ∈ E).card

private lemma cuts_per_pair {x y : V} (h : x ≠ y) :
    4 * (univ.filter fun s : Finset V => x ∈ s ∧ y ∉ s).card = Fintype.card (Finset V) := by
  have he : (univ.filter fun s : Finset V => x ∈ s ∧ y ∉ s) = Icc {x} (univ.erase y) := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_Icc, singleton_subset_iff]
    have : s ⊆ univ.erase y ↔ y ∉ s := by
      constructor
      · intro hs hy; exact notMem_erase _ _ (hs hy)
      · intro hy z hz; exact mem_erase.mpr ⟨fun hz' => hy (hz' ▸ hz), mem_univ _⟩
    rw [this]
  have hxy : {x} ⊆ (univ : Finset V).erase y := by simp [h]
  rw [he, card_Icc_finset hxy, Fintype.card_finset, card_singleton]
  have hpos : 0 < ((univ : Finset V).erase y).card := card_pos.mpr ⟨x, by simp [h]⟩
  have hcard := card_erase_add_one (mem_univ y)
  rw [card_univ] at hcard
  have hn : Fintype.card V = ((univ : Finset V).erase y).card - 1 + 2 := by omega
  rw [hn, pow_add]; ring

private lemma exists_cut (E : Finset (V × V)) (hirr : ∀ p ∈ E, p.1 ≠ p.2) {d : ℕ}
    (h : 4 * d * Fintype.card V < E.card) :
    ∃ s : Finset V, d * Fintype.card V < mass E s sᶜ := by
  let R (p : V × V) (s : Finset V) := p.1 ∈ s ∧ p.2 ∉ s
  have hc (s : Finset V) : mass E s sᶜ = (E.filter fun p => R p s).card := by
    unfold mass
    congr 1; ext p; simp [R, and_comm]
  have he : 4 * ∑ s : Finset V, mass E s sᶜ = E.card * Fintype.card (Finset V) := calc
    _ = 4 * ∑ p ∈ E, (univ.filter fun s : Finset V => R p s).card := by
      simp only [hc, card_filter]; rw [sum_comm]
    _ = ∑ p ∈ E, Fintype.card (Finset V) := by
      rw [mul_sum]; exact sum_congr rfl fun p hp => cuts_per_pair (hirr p hp)
    _ = _ := by simp
  by_contra! hn
  have hle := sum_le_sum (s := (univ : Finset (Finset V))) fun s _ => hn s
  have hle' : ∑ s : Finset V, mass E s sᶜ ≤ Fintype.card (Finset V) * (d * Fintype.card V) := by
    simpa using hle
  have hle'' : E.card * Fintype.card (Finset V) ≤ (4 * d * Fintype.card V) * Fintype.card (Finset V) := by
    rw [← he]; calc
      _ ≤ 4 * (Fintype.card (Finset V) * (d * Fintype.card V)) := Nat.mul_le_mul_left _ hle'
      _ = _ := by ring
  exact (Nat.mul_lt_mul_of_pos_right h Fintype.card_pos).not_ge hle''

omit [Fintype V] in
/-- Peeling a low-degree vertex preserves the strict excess. -/
private lemma peel (E : Finset (V × V)) {d : ℕ} (s u : Finset V) (hdis : Disjoint s u)
    (h : d * (s.card + u.card) < mass E s u) :
    ∃ S T : Finset V, Disjoint S T ∧ S.Nonempty ∧ T.Nonempty ∧
      (∀ x ∈ S, d < (T.filter fun y => (x,y) ∈ E).card) ∧
      (∀ y ∈ T, d < (S.filter fun x => (x,y) ∈ E).card) := by
  by_cases hs : ∃ x ∈ s, (u.filter fun y => (x,y) ∈ E).card ≤ d
  · obtain ⟨x,hx,hdeg⟩ := hs
    apply peel E (s.erase x) u (hdis.mono_left (erase_subset ..))
    have hcount : mass E (s.erase x) u + (u.filter fun y => (x,y) ∈ E).card = mass E s u := by
      simp only [mass, card_filter, sum_product]; exact sum_erase_add _ _ hx
    have he : d * (s.card + u.card) = d * ((s.erase x).card + u.card) + d := by
      rw [← card_erase_add_one hx]; ring
    omega
  by_cases ht : ∃ y ∈ u, (s.filter fun x => (x,y) ∈ E).card ≤ d
  · obtain ⟨y,hy,hdeg⟩ := ht
    apply peel E s (u.erase y) (hdis.mono_right (erase_subset ..))
    have hcount : mass E s (u.erase y) + (s.filter fun x => (x,y) ∈ E).card = mass E s u := by
      simp only [mass, card_filter, sum_product_right]; exact sum_erase_add _ _ hy
    have he : d * (s.card + u.card) = d * (s.card + (u.erase y).card) + d := by
      rw [← card_erase_add_one hy]; ring
    omega
  have hz : 0 < mass E s u := (Nat.zero_le _).trans_lt h
  obtain ⟨⟨x,y⟩, hxy⟩ := card_pos.mp hz
  have hxy' := mem_product.mp (mem_filter.mp hxy).1
  exact ⟨s,u,hdis,⟨x,hxy'.1⟩,⟨y,hxy'.2⟩, fun x hx => lt_of_not_ge fun hle => hs ⟨x,hx,hle⟩,
    fun y hy => lt_of_not_ge fun hle => ht ⟨y,hy,hle⟩⟩
termination_by s.card + u.card
decreasing_by all_goals first | have := card_erase_add_one hx; omega | have := card_erase_add_one hy; omega

/-- A directed color class with more than `4*d*n` edges has a nonempty
bipartite subrelation, on disjoint sides, with both minimum degrees `>d`. -/
theorem disjoint_core (E : Finset (V × V)) (hirr : ∀ p ∈ E, p.1 ≠ p.2) {d : ℕ}
    (h : 4 * d * Fintype.card V < E.card) :
    ∃ S T : Finset V, Disjoint S T ∧ S.Nonempty ∧ T.Nonempty ∧
      (∀ x ∈ S, d < (T.filter fun y => (x,y) ∈ E).card) ∧
      (∀ y ∈ T, d < (S.filter fun x => (x,y) ∈ E).card) := by
  obtain ⟨s,hs⟩ := exists_cut E hirr h
  apply peel E s sᶜ disjoint_compl_right
  rwa [card_add_card_compl]

/- ## List-disjoint finite rooted forests -/

private lemma fresh {I : Type*} (L : V → Finset V) {B : ℕ}
    (hsize : ∀ x, (L x).card ≤ B) (hinv : ∀ z, (univ.filter fun x => z ∈ L x).card ≤ B)
    (s : Finset I) (f : I → V) (P : Finset V) (hlarge : s.card * B ^ 2 < P.card) :
    ∃ w ∈ P, ∀ j ∈ s, Disjoint (L w) (L (f j)) := by
  let Q (j : I) := (L (f j)).biUnion fun z => univ.filter fun x => z ∈ L x
  have hQ (j : I) : (Q j).card ≤ B ^ 2 := calc
    _ ≤ (L (f j)).card * B := card_biUnion_le_card_mul _ _ _ fun z _ => hinv z
    _ ≤ B * B := Nat.mul_le_mul_right _ (hsize _)
    _ = B ^ 2 := (pow_two _).symm
  obtain ⟨w,hw,hn⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (card_biUnion_le_card_mul s Q _ fun j _ => hQ j) hlarge)
  refine ⟨w, hw, fun j hj => disjoint_left.mpr fun z hz hz' => ?_⟩
  exact hn (mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr ⟨z,hz',mem_filter.mpr ⟨mem_univ _,hz⟩⟩⟩)

/-- Greedy list-disjoint drawing of an arbitrary finite parent forest. A
root is its own parent; every other parent has strictly smaller `depth`.
A role can prescribe its own side and its own oriented link predicate. The
minimum supply at each stage only has to exceed `#I * B²`. -/
theorem disjoint_tree {I : Type*} [Fintype I] [Nonempty V]
    (L : V → Finset V) {B : ℕ} (hsize : ∀ x, (L x).card ≤ B)
    (hinv : ∀ z, (univ.filter fun x => z ∈ L x).card ≤ B)
    (parent : I → I) (depth : I → ℕ) (down : ∀ i, parent i ≠ i → depth (parent i) < depth i)
    (side : I → Finset V) (link : I → V → V → Prop)
    (roots : ∀ i, parent i = i → Fintype.card I * B^2 < (side i).card)
    (step : ∀ i, parent i ≠ i → ∀ v ∈ side (parent i),
      Fintype.card I * B^2 < ((side i).filter fun w => link i v w).card) :
    ∃ f : I → V, (∀ i, f i ∈ side i ∧ (parent i ≠ i → link i (f (parent i)) (f i))) ∧
      Pairwise (fun i j => Disjoint (L (f i)) (L (f j))) := by
  have draw (s : Finset I) : (∀ i ∈ s, parent i ∈ s) →
      ∃ f : I → V, (∀ i ∈ s, f i ∈ side i ∧ (parent i ≠ i → link i (f (parent i)) (f i))) ∧
        (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (L (f i)) (L (f j))) := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro closed
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨fun _ => Classical.arbitrary V, by simp, by simp⟩
      obtain ⟨i,hi,hm⟩ := s.exists_max_image depth hs
      have hpi {j : I} (hj : j ∈ s) (hne : j ≠ i) : parent j ≠ i := by
        by_cases hroot : parent j = j
        · rwa [hroot]
        · intro hp; exact (down j hroot).not_ge (hp ▸ hm j hj)
      have hcl (j : I) (hj : j ∈ s.erase i) : parent j ∈ s.erase i :=
        mem_erase.mpr ⟨hpi (mem_of_mem_erase hj) (mem_erase.mp hj).1, closed _ (mem_of_mem_erase hj)⟩
      obtain ⟨f,hf,hd⟩ := ih _ (erase_ssubset hi) hcl
      have pool : ∃ P : Finset V, Fintype.card I * B^2 < P.card ∧
          ∀ w ∈ P, w ∈ side i ∧ (parent i ≠ i → link i (f (parent i)) w) := by
        by_cases hr : parent i = i
        · exact ⟨side i, roots i hr, fun _ hw => ⟨hw, fun hn => (hn hr).elim⟩⟩
        · have hv := (hf _ (mem_erase.mpr ⟨hr, closed i hi⟩)).1
          exact ⟨_, step i hr _ hv, fun _ hw => ⟨(mem_filter.mp hw).1, fun _ => (mem_filter.mp hw).2⟩⟩
      obtain ⟨P,hP,hgood⟩ := pool
      obtain ⟨w,hw,hwdis⟩ := fresh L hsize hinv (s.erase i) f P
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (card_le_univ _)) hP)
      use Function.update f i w
      constructor
      · intro j hj
        by_cases hji : j = i
        · subst j; rw [Function.update_self]
          exact ⟨(hgood _ hw).1, fun hn => by rw [Function.update_of_ne hn]; exact (hgood _ hw).2 hn⟩
        · rw [Function.update_of_ne hji, Function.update_of_ne (hpi hj hji)]
          exact hf j (mem_erase.mpr ⟨hji,hj⟩)
      · intro j hj k hk hjk
        by_cases hji : j = i
        · subst j; simpa [Function.update_of_ne hjk.symm] using hwdis k (mem_erase.mpr ⟨hjk.symm,hk⟩)
        by_cases hki : k = i
        · subst k; simpa [Function.update_of_ne hji] using (hwdis j (mem_erase.mpr ⟨hji,hj⟩)).symm
        · rw [Function.update_of_ne hji, Function.update_of_ne hki]
          exact hd _ (mem_erase.mpr ⟨hji,hj⟩) _ (mem_erase.mpr ⟨hki,hk⟩) hjk
  obtain ⟨f,hf,hd⟩ := draw univ (by simp)
  exact ⟨f,fun i => hf i (mem_univ _), fun {i j} => hd i (mem_univ _) j (mem_univ _)⟩

/- The roles are one hub, two book endpoints at each mark, and one leaf of
   each orientation per page. Unneeded leaves can simply stay unused. -/
private abbrev Role (k t : ℕ) := Option (ML k × BookV (Fin t))
private abbrev node {k t : ℕ} (l : ML k) (v : BookV (Fin t)) : Role k t := some (l,v)

private def par {k t : ℕ} : Role k t → Role k t
  | none | some (_, .a) => none
  | some (l, .b) | some (l, .left _) => node l .a
  | some (l, .right _) => node l .b

private def level {k t : ℕ} : Role k t → ℕ
  | none => 0 | some (_, .a) => 1
  | some (_, .b) | some (_, .left _) => 2 | some (_, .right _) => 3

private def high {k t : ℕ} : Role k t → Bool
  | none | some (_, .b) | some (_, .left _) => true
  | some (_, .a) | some (_, .right _) => false

private structure Skeleton (E : Finset (V × V)) (L : V → Finset V) (k t : ℕ) where
  atNode : Role k t → V
  disj : Pairwise fun i j => Disjoint (L (atNode i)) (L (atNode j))
  hubMark : ∀ l, (atNode none, atNode (node l .a)) ∈ E
  spine : ∀ l, (atNode (node l .b), atNode (node l .a)) ∈ E
  highLeaf : ∀ l i, (atNode (node l (.left i)), atNode (node l .a)) ∈ E
  lowLeaf : ∀ l i, (atNode (node l .b), atNode (node l (.right i))) ∈ E

private lemma skeleton_exists (E : Finset (V × V)) (L : V → Finset V) {B k t : ℕ}
    (hirr : ∀ p ∈ E, p.1 ≠ p.2) (hsize : ∀ x, (L x).card ≤ B)
    (hinv : ∀ z, (univ.filter fun x => z ∈ L x).card ≤ B)
    (he : 4 * (Fintype.card (Role k t) * B^2) * Fintype.card V < E.card) :
    Nonempty (Skeleton E L k t) := by
  obtain ⟨S,T,_,⟨u,hu⟩,⟨v,hv⟩,hS,hT⟩ := disjoint_core E hirr he
  let : Nonempty V := ⟨u⟩
  let side (r : Role k t) := if high r then S else T
  let link (r : Role k t) (p c : V) := if high r then (c,p) ∈ E else (p,c) ∈ E
  have down (i : Role k t) (hn : par i ≠ i) : level (par i) < level i := by
    rcases i with _ | ⟨l,c⟩
    · exact (hn rfl).elim
    · cases c <;> exact Nat.lt_succ_self _
  have flip (i : Role k t) (hn : par i ≠ i) : high (par i) = !(high i) := by
    rcases i with _ | ⟨l,c⟩
    · exact (hn rfl).elim
    · cases c <;> rfl
  have largeS := (hT v hv).trans_le (card_le_card (filter_subset ..))
  have largeT := (hS u hu).trans_le (card_le_card (filter_subset ..))
  obtain ⟨f,hf,hd⟩ := disjoint_tree L hsize hinv (@par k t) level down side link
    (fun i _ => by dsimp only [side]; split <;> assumption) (by
      intro i hn x hx
      have hp := flip i hn
      cases hi : high i
      · have hx' : x ∈ S := by simpa [side,hp,hi] using hx
        simpa only [side, link, hi, Bool.false_eq_true, if_false] using hS x hx'
      · have hx' : x ∈ T := by simpa [side,hp,hi] using hx
        simpa only [side, link, hi, if_true] using hT x hx')
  refine ⟨⟨f,hd,fun l => (hf (node l .a)).2 (by simp [node,par]),
    fun l => (hf (node l .b)).2 (by simp [node,par]),
    fun l i => (hf (node l (.left i))).2 (by simp [node,par]),
    fun l i => (hf (node l (.right i))).2 (by simp [node,par])⟩⟩

/- ## Exact star colors and reading a labeled slot -/

private abbrev Slot (B : ℕ) := Option (Fin B)

/-- `none` is always the center. Padding slots may decode to the center;
only slots actually in a star mask will be used. -/
private structure Labels (L : V → Finset V) (B : ℕ) where
  code : V → V → Slot B
  read : V → Slot B → V
  center : ∀ x, code x x = none
  read_code : ∀ x z, z ∈ L x → read x (code x z) = z
  listed : ∀ x i, read x i ∈ L x

omit [Fintype V] in
private lemma labels_exists (L : V → Finset V) {B : ℕ} (hself : ∀ x, x ∈ L x)
    (hsize : ∀ x, (L x).card ≤ B) : Nonempty (Labels L B) := by
  let idx (x : V) : L x ↪ Fin B := Classical.choice <| Embedding.nonempty_of_card_le <| by
    simpa only [Fintype.card_coe, Fintype.card_fin] using hsize x
  let code (x z : V) : Slot B := if hz : z ∈ L x then
    if z = x then none else some (idx x ⟨z,hz⟩) else none
  have uniq (x : V) : Set.InjOn (code x) (L x) := by
    intro z hz q hq eq
    change z ∈ L x at hz
    change q ∈ L x at hq
    by_cases hzx : z = x <;> by_cases hqx : q = x
    · exact hzx.trans hqx.symm
    · simp [code, hq, hzx, hqx] at eq
    · simp [code, hz, hzx, hqx] at eq
    · have he : idx x ⟨z,hz⟩ = idx x ⟨q,hq⟩ := by
        simpa only [code, dif_pos hz, dif_pos hq, if_neg hzx, if_neg hqx, Option.some.injEq] using eq
      exact congrArg Subtype.val ((idx x).injective he)
  let read (x : V) (i : Slot B) := if h : ∃ z ∈ L x, code x z = i then h.choose else x
  refine ⟨⟨code,read,fun x => by simp [code, hself], ?_, ?_⟩⟩
  · intro x z hz
    have h : ∃ w ∈ L x, code x w = code x z := ⟨z,hz,rfl⟩
    dsimp only [read]; rw [dif_pos h]; exact uniq x h.choose_spec.1 hz h.choose_spec.2
  · intro x i; dsimp only [read]; split <;> rename_i h
    · exact h.choose_spec.1
    · exact hself x

private noncomputable def mask {B : ℕ} {L : V → Finset V} (D : Labels L B) (G : SimpleGraph V)
    (x y : V) : Finset (Slot B) := (G.neighborFinset y ∩ L x).image (D.code x)

private lemma mask_card {B : ℕ} {L : V → Finset V} (D : Labels L B) (G : SimpleGraph V) (x y : V) :
    (mask D G x y).card = star G L x y := by
  apply card_image_of_injOn
  intro z hz w hw he
  exact (D.read_code _ _ (mem_inter.mp hz).2).symm.trans <|
    (congrArg (D.read x) he).trans (D.read_code _ _ (mem_inter.mp hw).2)

private lemma mask_none {B : ℕ} {L : V → Finset V} (D : Labels L B) {G : SimpleGraph V} {x y : V}
    (hx : x ∈ L x) (hxy : G.Adj x y) : none ∈ mask D G x y :=
  mem_image.mpr ⟨x, mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hxy.symm,hx⟩,D.center x⟩

private lemma read_mask {B : ℕ} {L : V → Finset V} (D : Labels L B) {G : SimpleGraph V} {x y : V}
    {i : Slot B} (hi : i ∈ mask D G x y) : G.Adj y (D.read x i) ∧ D.code x (D.read x i) = i := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  rw [D.read_code x z (mem_inter.mp hz).2]
  exact ⟨(G.mem_neighborFinset _ _).mp (mem_inter.mp hz).1,rfl⟩

private inductive Link {k B : ℕ} : Role k B → Role k B → Prop where
  | hubMark (l : ML k) : Link none (node l .a)
  | spine (l : ML k) : Link (node l .b) (node l .a)
  | highLeaf (l : ML k) (i : Fin B) : Link (node l (.left i)) (node l .a)
  | lowLeaf (l : ML k) (i : Fin B) : Link (node l .b) (node l (.right i))

private def usable {k B : ℕ} (a b : Finset (Slot B)) : Set (Role k B × Slot B) :=
  {p | p.2 ∈ if high p.1 then a else b}

/-- The abstract slot drawing only provides a high-slot/low-center star and
a high-center/low-slot star. In particular, it gives no high-slot/low-slot edge. -/
private structure Diagram (G : SimpleGraph V) (k B : ℕ) (a b : Finset (Slot B)) where
  val : Role k B × Slot B → V
  inj : Set.InjOn val (usable a b)
  hi : ∀ {r s i}, Link r s → i ∈ a → G.Adj (val (r,i)) (val (s,none))
  lo : ∀ {r s i}, Link r s → i ∈ b → G.Adj (val (r,none)) (val (s,i))

private lemma diagram_exists {L : V → Finset V} {E : Finset (V × V)} {k B : ℕ}
    (D : Labels L B) (G : SimpleGraph V) (a b : Finset (Slot B)) (s : Skeleton E L k B)
    (hself : ∀ x, x ∈ L x)
    (hcolor : ∀ x y, (x,y) ∈ E → mask D G x y = a ∧ mask D G y x = b) :
    Nonempty (Diagram G k B a b) := by
  let val (p : Role k B × Slot B) := D.read (s.atNode p.1) p.2
  have read₀ (x : V) : D.read x none = x := (D.center x) ▸ D.read_code x x (hself x)
  have edge {r q : Role k B} (h : Link r q) : (s.atNode r,s.atNode q) ∈ E := by
    cases h with
    | hubMark l => exact s.hubMark l
    | spine l => exact s.spine l
    | highLeaf l i => exact s.highLeaf l i
    | lowLeaf l i => exact s.lowLeaf l i
  have hi' {r q : Role k B} {i : Slot B} (h : Link r q) (hm : i ∈ a) :=
    read_mask D (show i ∈ mask D G (s.atNode r) (s.atNode q) by rwa [(hcolor _ _ (edge h)).1])
  have lo' {r q : Role k B} {i : Slot B} (h : Link r q) (hm : i ∈ b) :=
    read_mask D (show i ∈ mask D G (s.atNode q) (s.atNode r) by rwa [(hcolor _ _ (edge h)).2])
  have recover {p : Role k B × Slot B} (hp : p ∈ usable a b) : D.code (s.atNode p.1) (val p) = p.2 := by
    rcases p with ⟨_|⟨l,c⟩, i⟩
    · exact (hi' (.hubMark (.inl (.inl .AB))) hp).2
    · cases c with
      | a => exact (lo' (.spine l) hp).2
      | b => exact (hi' (.spine l) hp).2
      | left j => exact (hi' (.highLeaf l j) hp).2
      | right j => exact (lo' (.lowLeaf l j) hp).2
  refine ⟨⟨val, ?_, ?_, ?_⟩⟩
  · rintro ⟨r,i⟩ hp ⟨q,j⟩ hq he
    have hr : r = q := by
      by_contra hn
      exact disjoint_left.mp (s.disj hn) (D.listed (s.atNode r) i)
        (he ▸ D.listed (s.atNode q) j : val (r,i) ∈ L (s.atNode q))
    subst q
    exact Prod.ext rfl <| (recover hp).symm.trans <| (congrArg (D.code (s.atNode r)) he).trans (recover hq)
  · intro r q i h hm; dsimp only [val]; rw [read₀]; exact (hi' h hm).1.symm
  · intro r q i h hm; dsimp only [val]; rw [read₀]; exact (lo' h hm).1

/- ## Routing the canonical `FanGuest.W` through those two stars -/

private abbrev Tag (B : ℕ) := Fin B ⊕ Fin B

private def mapPage {I J : Type*} (e : I → J) : BookV I → BookV J
  | .a => .a | .b => .b | .left i => .left (e i) | .right i => .right (e i)

private lemma mapPage_inj {I J : Type*} (e : I ↪ J) : Injective (mapPage e) := by
  rintro (_|_|i|i) (_|_|j|j) h <;> simp_all [mapPage]

private lemma mapPage_arc {I J : Type*} (e : I → J) {v w : BookV I} (h : bookArc v w) :
    bookArc (mapPage e v) (mapPage e w) := by
  cases v <;> cases w <;> simp_all [mapPage, bookArc]

/-- Local address (center role, slot within it). A high anchor `inl i`
sits at the tip with a private low leaf; a low anchor `inr j` sits at the
mark with a private high leaf. The tip and the mark use the center slots. -/
private def localPos {B : ℕ} : BookV (Tag B) → BookV (Fin B) × Slot B
  | .a => (.a,none) | .b => (.b,none)
  | .left (.inl i) => (.b,some i) | .right (.inl i) => (.right i,none)
  | .left (.inr j) => (.left j,none) | .right (.inr j) => (.a,some j)

private lemma localPos_inj {B : ℕ} : Injective (@localPos B) := by
  rintro (_|_|(i|i)|(i|i)) (_|_|(j|j)|(j|j)) h <;> simp_all [localPos]

private def bookPos {k B : ℕ} (l : ML k) (c : BookV (Tag B)) : Role k B × Slot B :=
  (node l (localPos c).1, (localPos c).2)

private def raw {B k m t : ℕ} (p : AP k m ↪ Slot B) (e : Fin t ↪ Tag B) : WV k m t → Role k B × Slot B
  | .inl v => (none, p v)
  | .inr (l,c) => bookPos l (mapPage e c)

private lemma raw_inj {B k m t : ℕ} (p : AP k m ↪ Slot B) (e : Fin t ↪ Tag B) : Injective (raw p e) := by
  rintro (v|⟨l,c⟩) (w|⟨l',c'⟩) he
  · exact congrArg Sum.inl (p.injective (congrArg Prod.snd he))
  · simp [raw,bookPos,node] at he
  · simp [raw,bookPos,node] at he
  · simp only [raw,bookPos,node,Prod.mk.injEq,Option.some.injEq] at he
    exact congrArg Sum.inr <| Prod.ext he.1.1 <| mapPage_inj e <| localPos_inj <| Prod.ext he.1.2 he.2

private def anchored {B : ℕ} (a b : Finset (Slot B)) : BookV (Tag B) → Prop
  | .a | .b => True
  | .left i | .right i => i ∈ a.eraseNone.disjSum b.eraseNone

private lemma bookPos_usable {k B : ℕ} {a b : Finset (Slot B)} (ha : none ∈ a) (hb : none ∈ b) (l : ML k) :
    ∀ v, anchored a b v → bookPos l v ∈ usable a b := by
  rintro (_|_|(i|i)|(i|i)) h
  · exact hb
  · exact ha
  · exact mem_eraseNone.mp (inl_mem_disjSum.mp h)
  · exact ha
  · exact hb
  · exact mem_eraseNone.mp (inr_mem_disjSum.mp h)

omit [Fintype V] in
private lemma route_arc {G : SimpleGraph V} {k B : ℕ} {a b : Finset (Slot B)} (D : Diagram G k B a b)
    (ha : none ∈ a) (l : ML k) {u v : BookV (Tag B)} (hu : anchored a b u) (hv : anchored a b v)
    (h : bookArc u v) : G.Adj (D.val (bookPos l u)) (D.val (bookPos l v)) := by
  cases u with
  | a => cases v with
    | b => exact (D.hi (.spine l) ha).symm
    | left z => cases z with
      | inl i => exact (D.hi (.spine l) (mem_eraseNone.mp (inl_mem_disjSum.mp hv))).symm
      | inr i => exact (D.hi (.highLeaf l i) ha).symm
    | _ => exact h.elim
  | b => cases v <;> exact h.elim
  | left z => cases v with
    | right w =>
      obtain rfl : z = w := h
      cases z with
      | inl i => exact D.hi (.lowLeaf l i) (mem_eraseNone.mp (inl_mem_disjSum.mp hu))
      | inr i => exact D.lo (.highLeaf l i) (mem_eraseNone.mp (inr_mem_disjSum.mp hu))
    | _ => exact h.elim
  | right z => cases v with
    | b => cases z with
      | inl i => exact (D.hi (.lowLeaf l i) ha).symm
      | inr i => exact (D.lo (.spine l) (mem_eraseNone.mp (inr_mem_disjSum.mp hu))).symm
    | _ => exact h.elim

omit [Fintype V] in
private lemma diagram_copy {G : SimpleGraph V} {k m t B : ℕ} {a b : Finset (Slot B)} (D : Diagram G k B a b)
    (ha : none ∈ a) (hb : none ∈ b) (hpoints : Fintype.card (AP k m) ≤ a.card)
    (hpages : t ≤ a.card + b.card - 2) : W k m t ⊑ G := by
  obtain ⟨p,hp⟩ := Embedding.exists_of_card_le_finset (s := a) hpoints
  have hcap : Fintype.card (Fin t) ≤ (a.eraseNone.disjSum b.eraseNone).card := by
    rw [Fintype.card_fin, card_disjSum, card_eraseNone_of_mem ha, card_eraseNone_of_mem hb]
    have h1 := card_pos.mpr ⟨none,ha⟩; have h2 := card_pos.mpr ⟨none,hb⟩
    omega
  obtain ⟨e,he⟩ := Embedding.exists_of_card_le_finset hcap
  have ok (c : BookV (Fin t)) : anchored a b (mapPage e c) := by
    cases c with
    | a | b => trivial
    | left i | right i => exact he (Set.mem_range_self i)
  have usable' (v : WV k m t) : raw p e v ∈ usable a b := by
    rcases v with v | ⟨l,c⟩
    · exact hp (Set.mem_range_self v)
    · exact bookPos_usable ha hb l _ (ok c)
  have routed (l : ML k) {u v : BookV (Fin t)} (h : (book (Fin t)).Adj u v) :
      G.Adj (D.val (bookPos l (mapPage e u))) (D.val (bookPos l (mapPage e v))) := by
    rcases h.2 with huv | hvu
    · exact route_arc D ha l (ok u) (ok v) (mapPage_arc e huv)
    · exact (route_arc D ha l (ok v) (ok u) (mapPage_arc e hvu)).symm
  refine ⟨⟨⟨D.val ∘ raw p e, ?_⟩, fun {u v} h => raw_inj p e (D.inj (usable' u) (usable' v) h)⟩⟩
  rintro (v|⟨l,c⟩) (w|⟨l',c'⟩) h
  · exact h.elim
  · obtain ⟨_,rfl⟩ := h
    exact D.hi (.hubMark l') (hp (Set.mem_range_self v))
  · obtain ⟨_,rfl⟩ := h
    exact (D.hi (.hubMark l) (hp (Set.mem_range_self w))).symm
  · obtain ⟨rfl,hp'⟩ := h
    exact routed _ hp'

/- ## Counting the monochromatic classes -/

set_option linter.unusedVariables false in
/-- A uniform coefficient for the oriented-edge count. The stronger bound
obtained here does not use `m` or `t`: after choosing the two stars, leaves
can be indexed by the available slots themselves. -/
noncomputable def bound (B k m t : ℕ) : ℕ :=
  Fintype.card (Finset (Option (Fin B)) × Finset (Option (Fin B))) *
    (4 * (Fintype.card (Option (ML k × BookV (Fin B))) * B^2))

/-- Ordinary bounded-palette lemma. Neither a prior quotient nor any
regularity, codegree, induced-copy, or partiteness assumption is needed. -/
theorem card_richPairs_le (G : SimpleGraph V) (L : V → Finset V) (B k m t : ℕ)
    (hself : ∀ x, x ∈ L x) (hsize : ∀ x, (L x).card ≤ B)
    (hinv : ∀ z, (univ.filter fun x => z ∈ L x).card ≤ B)
    (hfree : (W k m t).Free G) :
    (richPairs G L k m t).card ≤ bound B k m t * Fintype.card V := by
  obtain ⟨D⟩ := labels_exists L hself hsize
  let Z := richPairs G L k m t
  let Color := Finset (Slot B) × Finset (Slot B)
  let col (p : V × V) : Color := (mask D G p.1 p.2, mask D G p.2 p.1)
  let d := Fintype.card (Role k B) * B^2
  have mono (c : Color) : (Z.filter fun p => col p = c).card ≤ 4*d*Fintype.card V := by
    let E := Z.filter fun p => col p = c
    by_contra! big
    have rich {x y : V} (h : (x,y) ∈ E) := mem_richPairs.mp (mem_filter.mp h).1
    have color (x y : V) (h : (x,y) ∈ E) : mask D G x y = c.1 ∧ mask D G y x = c.2 := by
      have hc : col (x,y) = c := (mem_filter.mp h).2
      exact ⟨congrArg Prod.fst hc,congrArg Prod.snd hc⟩
    have hirr (q : V × V) (hq : q ∈ E) : q.1 ≠ q.2 := (rich (x := q.1) (y := q.2) hq).1.ne
    obtain ⟨s⟩ := skeleton_exists (k := k) (t := B) E L hirr hsize hinv big
    obtain ⟨Q⟩ := diagram_exists D G _ _ s hself color
    let l₀ : ML k := .inl (.inl .AB)
    have edge := s.hubMark l₀
    obtain ⟨hxy,hA,ht⟩ := rich edge
    obtain ⟨hc,hc'⟩ := color _ _ edge
    have ha := hc ▸ mask_none D (hself _) hxy
    have hb := hc' ▸ mask_none D (hself _) hxy.symm
    rw [← mask_card D, hc] at hA
    rw [← mask_card D, ← mask_card D G (s.atNode (node l₀ .a)) (s.atNode none), hc,hc'] at ht
    exact hfree (diagram_copy Q ha hb hA ht)
  calc
    _ = ∑ c : Color, (Z.filter fun p => col p = c).card :=
      card_eq_sum_card_fiberwise fun p _ => mem_univ (col p)
    _ ≤ ∑ _c : Color, 4*d*Fintype.card V := sum_le_sum fun c _ => mono c
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, bound, Color, Slot, d, Role, Nat.mul_assoc]

/-- A purely arithmetic expression for the coefficient. -/
theorem bound_eq (B k m t : ℕ) : bound B k m t =
    (2 ^ (B+1))^2 * (4 * ((1 + (52 + 4*k) * (2 + 2*B)) * B^2)) := by
  let e : BookV (Fin B) ≃ Bool ⊕ (Bool × Fin B) := {
    toFun := fun | .a => .inl false | .b => .inl true | .left i => .inr (false,i) | .right i => .inr (true,i)
    invFun := fun | .inl false => .a | .inl true => .b | .inr (false,i) => .left i | .inr (true,i) => .right i
    left_inv := by rintro (_|_|_|_) <;> rfl
    right_inv := by rintro ((_|_)|⟨_|_,i⟩) <;> rfl }
  have hbook : Fintype.card (BookV (Fin B)) = 2+2*B := by
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  simp only [bound,Fintype.card_prod,Fintype.card_finset,Fintype.card_option,Fintype.card_fin,hbook,card_ML]
  ring

/-- Natural subtraction gives exactly the usual real threshold on adjacent
pairs: both centers contribute a slot. -/
theorem mem_richPairs_iff_real {G : SimpleGraph V} {L : V → Finset V} (hself : ∀ x, x ∈ L x)
    {x y : V} {k m t : ℕ} : (x,y) ∈ richPairs G L k m t ↔
      G.Adj x y ∧ (Fintype.card (AP k m) : ℝ) ≤ star G L x y ∧
      (t : ℝ) ≤ (star G L x y : ℝ) + star G L y x - 2 := by
  rw [mem_richPairs]; apply and_congr_right; intro hxy
  have pos {v w : V} (h : G.Adj v w) : 0 < star G L v w :=
    card_pos.mpr ⟨v, mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm,hself _⟩⟩
  have h₁ := pos hxy; have h₂ := pos hxy.symm
  have hs : 2 ≤ star G L x y + star G L y x := by omega
  have hr : ((star G L x y + star G L y x - 2 : ℕ) : ℝ) = (star G L x y : ℝ) + star G L y x - 2 := by
    rw [Nat.cast_sub hs, Nat.cast_add, Nat.cast_ofNat]
  rw [← hr]; norm_cast

/-- Taking subgraphs and shrinking lists can only decrease the star sizes. -/
theorem star_mono {H G : SimpleGraph V} {K L : V → Finset V} (hHG : H ≤ G) (hKL : ∀ x, K x ⊆ L x)
    (x y : V) : star H K x y ≤ star G L x y :=
  card_le_card <| inter_subset_inter (fun _ hz => (G.mem_neighborFinset _ _).mpr (hHG ((H.mem_neighborFinset _ _).mp hz))) (hKL x)

theorem richPairs_mono {H G : SimpleGraph V} {K L : V → Finset V} (hHG : H ≤ G) (hKL : ∀ x, K x ⊆ L x)
    (k m t : ℕ) : richPairs H K k m t ⊆ richPairs G L k m t := by
  rintro ⟨x,y⟩ h
  obtain ⟨hxy,h₁,h₂⟩ := mem_richPairs.mp h
  have hx := star_mono hHG hKL x y; have hy := star_mono hHG hKL y x
  exact mem_richPairs.mpr ⟨hHG hxy,h₁.trans hx, h₂.trans (Nat.sub_le_sub_right (Nat.add_le_add hx hy) 2)⟩

/-- Delete an ordinary (unordered) edge if at least one orientation is rich. -/
noncomputable def pruneRich (G : SimpleGraph V) (L : V → Finset V) (k m t : ℕ) : SimpleGraph V :=
  G.deleteEdges ((richPairs G L k m t).image fun p => s(p.1,p.2))

theorem pruneRich_le (G : SimpleGraph V) (L : V → Finset V) (k m t : ℕ) : pruneRich G L k m t ≤ G :=
  G.deleteEdges_le _

/-- Cost in *unordered* edges, no factor of two needed. -/
theorem pruneRich_cost (G : SimpleGraph V) (L : V → Finset V) (B k m t : ℕ)
    (hself : ∀ x, x ∈ L x) (hsize : ∀ x, (L x).card ≤ B)
    (hinv : ∀ z, (univ.filter fun x => z ∈ L x).card ≤ B) (hfree : (W k m t).Free G) :
    G.edgeFinset.card ≤ (pruneRich G L k m t).edgeFinset.card + bound B k m t * Fintype.card V := by
  rw [pruneRich,edgeFinset_deleteEdges]
  exact card_le_card_sdiff_add_card.trans <| Nat.add_le_add_left
    (card_image_le.trans (card_richPairs_le G L B k m t hself hsize hinv hfree)) _

/-- No new rich pair after recomputation inside any further subgraph. -/
theorem richPairs_eq_empty_of_le_prune {G H : SimpleGraph V} {L K : V → Finset V} {k m t : ℕ}
    (hH : H ≤ pruneRich G L k m t) (hK : ∀ x, K x ⊆ L x) : richPairs H K k m t = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨x,y⟩ h
  have hm := richPairs_mono (hH.trans (pruneRich_le ..)) hK k m t h
  exact (deleteEdges_adj.mp (hH (mem_richPairs.mp h).1)).2 (mem_image_of_mem (fun p : V × V => s(p.1,p.2)) hm)

/-- The sharp uniform sum cap on every surviving edge, even after shrinking
lists and deleting further edges. This is the form needed for recomputed
heavy-mate lists at a fixed codegree threshold. -/
theorem sum_star_le_of_le_prune {G H : SimpleGraph V} {L K : V → Finset V} {k m t : ℕ}
    (hH : H ≤ pruneRich G L k m t) (hK : ∀ x, K x ⊆ L x) (ht : t+1 ≤ 2 * Fintype.card (AP k m))
    {x y : V} (hxy : H.Adj x y) : star H K x y + star H K y x ≤ 2 * Fintype.card (AP k m) := by
  by_contra! big
  have no (v w : V) : (v,w) ∉ richPairs H K k m t := by rw [richPairs_eq_empty_of_le_prune hH hK]; simp
  by_cases ha : Fintype.card (AP k m) ≤ star H K x y
  · exact no x y (mem_richPairs.mpr ⟨hxy,ha,by omega⟩)
  · exact no y x (mem_richPairs.mpr ⟨hxy.symm,by omega,by omega⟩)

end Erdos713.FanPalette
