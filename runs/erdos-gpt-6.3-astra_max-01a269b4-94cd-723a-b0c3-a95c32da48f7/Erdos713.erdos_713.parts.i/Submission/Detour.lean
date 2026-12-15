import Submission.PadDef

/-!
# Detours for simultaneous sections

An oriented tile charges its source coordinates, but not its target, to its
set of tags. Thus a simple chain can be composed without charging the meeting
bank twice. We apply this first to the complement of one arc on a cycle and
then to two sections chosen independently at each letter.
-/

namespace EP713
open Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {L M : V} {k m n l : ℕ}

private lemma mem_bank_iff {u : Occ → V} {w : V} : w ∈ bank u ↔ ∃ o, u o = w := by
  simp [bank]

private lemma bank_bound (u : Occ → V) : (bank u).card ≤ 4 := by
  exact card_image_le.trans (by rw [card_univ]; decide)

namespace Tile

theorem core_bound (a : Tile V) (k : ℕ) : (a.core k).card ≤ 9*k := by
  unfold core
  have hc : ((range k).image a.c).card ≤ k := card_image_le.trans_eq (card_range _)
  have ht := card_biUnion_le_card_mul (range k) (fun i => bank (a.t i)) 4
    (fun _ _ => bank_bound _)
  have hp := card_biUnion_le_card_mul (Ioo 0 k) (fun i => bank (a.p i)) 4
    (fun _ _ => bank_bound _)
  rw [card_range] at ht
  rw [Nat.card_Ioo] at hp
  refine (card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _) le_rfl).trans ?_)
  omega

theorem core_disjoint {a : Tile V} (h : a.Valid G L M k) (b : Bool) :
    Disjoint (a.core k) (bank (a.side k b)) := by
  have aux (j : ℕ) (hj : j = 0 ∨ j = k) : Disjoint (a.core k) (bank (a.p j)) := by
    have hjk : j ≤ k := by omega
    refine disjoint_left.mpr ?_
    intro w hw hw'
    obtain ⟨o, rfl⟩ := mem_bank_iff.mp hw'
    rcases mem_core.mp hw with ⟨i, hi, he⟩ | ⟨i, r, hi, he⟩ | ⟨i, r, hi, hik, he⟩
    · exact h.pc j i hjk hi o he.symm
    · exact h.pt j i hjk hi o r he.symm
    · have := (h.pp i j hik.le hjk r o he).1
      omega
  cases b
  · exact aux 0 (.inl rfl)
  · exact aux k (.inr rfl)

/-! ## Reindexing the carriers and reversing a tile -/

private lemma carrier_add (L M : V) (k i : ℕ) :
    carrier (carrier L M k) (carrier M L k) i = carrier L M (k+i) := by
  unfold carrier
  split_ifs <;> first | rfl | omega

private lemma avoid_carriers (v L M : V) (k : ℕ) :
    (v ≠ carrier L M k ∧ v ≠ carrier M L k) ↔ v ≠ L ∧ v ≠ M := by
  unfold carrier
  split <;> simp [and_comm]

private def rev (a : Tile V) (k : ℕ) : Tile V where
  p i := a.p (k-i)
  t i := a.t (k-(i+1))
  c i := a.c (k-(i+1))

private lemma rev_valid {a : Tile V} (h : a.Valid G L M k) :
    (a.rev k).Valid G (carrier L M k) (carrier M L k) k := by
  constructor <;> simp only [rev]
  · intro i hi o
    rw [carrier_add, show carrier L M (k+i) = carrier L M (k-i) from by
      unfold carrier; split_ifs <;> first | rfl | omega]
    exact h.on_car _ (by omega) o
  · intro i hi o
    rw [show k-i = k-(i+1)+1 by omega]
    exact h.right _ (by omega) o
  · intro i hi o
    exact h.left _ (by omega) o
  · intro i hi o
    exact h.center _ (by omega) o
  · intro i j hi hj o r e
    obtain ⟨he, hor⟩ := h.pp _ _ (by omega) (by omega) o r e
    exact ⟨by omega, hor⟩
  · intro i j hi hj o r e
    obtain ⟨he, hor⟩ := h.tt _ _ (by omega) (by omega) o r e
    exact ⟨by omega, hor⟩
  · intro i j hi hj e
    have := h.cc _ _ (by omega) (by omega) e
    omega
  · intro i j hi hj o r
    exact h.pt _ _ (by omega) (by omega) o r
  · intro i j hi hj o
    exact h.pc _ _ (by omega) (by omega) o
  · intro i j hi hj o
    exact h.tc _ _ (by omega) (by omega) o
  · intro i hi o
    exact (avoid_carriers ..).mpr (h.p_car _ (by omega) o)
  · intro i hi o
    exact (avoid_carriers ..).mpr (h.t_car _ (by omega) o)
  · intro i hi
    exact (avoid_carriers ..).mpr (h.c_car _ (by omega))

private lemma rev_core (a : Tile V) (k : ℕ) : (a.rev k).core k ⊆ a.core k := by
  intro w hw
  apply mem_core.mpr
  rcases mem_core.mp hw with ⟨i, hi, rfl⟩ | ⟨i, o, hi, rfl⟩ | ⟨i, o, hi, hik, rfl⟩
  · exact .inl ⟨k-(i+1), by omega, rfl⟩
  · exact .inr (.inl ⟨k-(i+1), o, by omega, rfl⟩)
  · exact .inr (.inr ⟨k-i, o, by omega, by omega, rfl⟩)

private lemma rev_start (a : Tile V) (k : ℕ) : (a.rev k).p 0 = a.p k := rfl

private lemma rev_end (a : Tile V) (k : ℕ) : (a.rev k).p k = a.p 0 := by
  simp [rev]

/-! ## Concatenation

To join `a` and `d`, require disjointness only of the parts *outside*
the joining bank. The comparisons with the bank itself can always be made
inside one of the two tiles, even at the boundary indices.
-/

private lemma p_src (a : Tile V) {i k : ℕ} (hi : i < k) (o : Occ) :
    a.p i o ∈ a.tags k false := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · exact mem_union_left _ (mem_bank_iff.mpr ⟨o, rfl⟩)
  · exact mem_union_right _ (mem_core.mpr (.inr (.inr ⟨i, o, h, hi, rfl⟩)))

private lemma p_dst (a : Tile V) {i k : ℕ} (hi : i ≤ k) (h : 0 < i) (o : Occ) :
    a.p i o ∈ a.tags k true := by
  rcases hi.eq_or_lt with rfl | hi
  · exact mem_union_left _ (mem_bank_iff.mpr ⟨o, rfl⟩)
  · exact mem_union_right _ (mem_core.mpr (.inr (.inr ⟨i, o, h, hi, rfl⟩)))

private lemma c_tag (a : Tile V) {i k : ℕ} {b : Bool} (hi : i < k) :
    a.c i ∈ a.tags k b :=
  mem_union_right _ (mem_core.mpr (.inl ⟨i, hi, rfl⟩))

private lemma t_tag (a : Tile V) {i k : ℕ} {b : Bool} (hi : i < k) (o : Occ) :
    a.t i o ∈ a.tags k b :=
  mem_union_right _ (mem_core.mpr (.inr (.inl ⟨i, o, hi, rfl⟩)))

private def glue (a d : Tile V) (n : ℕ) : Tile V where
  p i := if i < n then a.p i else d.p (i-n)
  t i := if i < n then a.t i else d.t (i-n)
  c i := if i < n then a.c i else d.c (i-n)

private lemma glue_start (a d : Tile V) (hn : 0 < n) : (a.glue d n).p 0 = a.p 0 := by
  simp [glue, hn]

private lemma glue_end (a d : Tile V) (n l : ℕ) : (a.glue d n).p (n+l) = d.p l := by
  simp [glue]

private lemma glue_core (a d : Tile V) (n l : ℕ) :
    (a.glue d n).core (n+l) ⊆ a.core n ∪ d.tags l false := by
  intro w hw
  rcases mem_core.mp hw with ⟨i, hi, rfl⟩ | ⟨i, o, hi, rfl⟩ | ⟨i, o, hi, hik, rfl⟩
  · simp only [glue]; split
    · exact mem_union_left _ (mem_core.mpr (.inl ⟨i, by omega, rfl⟩))
    · exact mem_union_right _ (d.c_tag (by omega))
  · simp only [glue]; split
    · exact mem_union_left _ (mem_core.mpr (.inr (.inl ⟨i, o, by omega, rfl⟩)))
    · exact mem_union_right _ (d.t_tag (by omega) o)
  · simp only [glue]; split
    · exact mem_union_left _ (mem_core.mpr (.inr (.inr ⟨i, o, hi, by omega, rfl⟩)))
    · exact mem_union_right _ (d.p_src (by omega) o)

private lemma glue_valid {a d : Tile V}
    (ha : a.Valid G L M n) (hd : d.Valid G (carrier L M n) (carrier M L n) l)
    (hjoin : a.p n = d.p 0) (hsep : Disjoint (a.tags n false) (d.tags l true)) :
    (a.glue d n).Valid G L M (n+l) := by
  have pL {i : ℕ} (h : i ≤ n) : (a.glue d n).p i = a.p i := by
    rcases h.eq_or_lt with rfl | h
    · simp [glue, hjoin]
    · simp [glue, h]
  have pR {i : ℕ} (h : n ≤ i) : (a.glue d n).p i = d.p (i-n) := by
    simp [glue, not_lt.mpr h]
  have tL {i : ℕ} (h : i < n) : (a.glue d n).t i = a.t i := by simp [glue, h]
  have tR {i : ℕ} (h : n ≤ i) : (a.glue d n).t i = d.t (i-n) := by simp [glue, not_lt.mpr h]
  have cL {i : ℕ} (h : i < n) : (a.glue d n).c i = a.c i := by simp [glue, h]
  have cR {i : ℕ} (h : n ≤ i) : (a.glue d n).c i = d.c (i-n) := by simp [glue, not_lt.mpr h]
  have sep {v w : V} (hv : v ∈ a.tags n false) (hw : w ∈ d.tags l true) : v ≠ w := by
    rintro rfl
    exact disjoint_left.mp hsep hv hw
  constructor
  · intro i hi o
    rcases lt_or_ge i n with u | u
    · rw [pL u.le]
      exact ha.on_car i u.le o
    · rw [pR u]
      have := hd.on_car (i-n) (by omega) o
      rwa [carrier_add, Nat.add_sub_of_le u] at this
  · intro i hi o
    rcases lt_or_ge i n with u | u
    · rw [tL u, pL u.le]
      exact ha.left i u o
    · rw [tR u, pR u]
      exact hd.left _ (by omega) o
  · intro i hi o
    rcases lt_or_ge i n with u | u
    · rw [tL u, pL (show i+1 ≤ n from u)]
      exact ha.right i u o
    · rw [tR u, pR (show n ≤ i+1 by omega), show i+1-n = i-n+1 by omega]
      exact hd.right _ (by omega) o
  · intro i hi o
    rcases lt_or_ge i n with u | u
    · rw [tL u, cL u]
      exact ha.center i u o
    · rw [tR u, cR u]
      exact hd.center _ (by omega) o
  · intro i j hi hj o r e
    by_cases left : i ≤ n ∧ j ≤ n
    · rw [pL left.1, pL left.2] at e
      exact ha.pp _ _ left.1 left.2 o r e
    by_cases right : n ≤ i ∧ n ≤ j
    · rw [pR right.1, pR right.2] at e
      have h := hd.pp _ _ (by omega) (by omega) o r e
      exact ⟨by omega, h.2⟩
    rcases lt_or_ge i n with u | u
    · rw [pL u.le, pR (show n ≤ j by omega)] at e
      exact False.elim (sep (a.p_src u o) (d.p_dst (by omega) (by omega) r) e)
    · rw [pR u, pL (show j ≤ n by omega)] at e
      exact False.elim (sep (a.p_src (by omega) r) (d.p_dst (by omega) (by omega) o) e.symm)
  · intro i j hi hj o r e
    rcases lt_or_ge i n with u | u <;> rcases lt_or_ge j n with v | v
    · rw [tL u, tL v] at e
      exact ha.tt _ _ u v o r e
    · rw [tL u, tR v] at e
      exact False.elim (sep (a.t_tag u o) (d.t_tag (by omega) r) e)
    · rw [tR u, tL v] at e
      exact False.elim (sep (a.t_tag v r) (d.t_tag (by omega) o) e.symm)
    · rw [tR u, tR v] at e
      have h := hd.tt _ _ (by omega) (by omega) o r e
      exact ⟨by omega, h.2⟩
  · intro i j hi hj e
    rcases lt_or_ge i n with u | u <;> rcases lt_or_ge j n with v | v
    · rw [cL u, cL v] at e
      exact ha.cc _ _ u v e
    · rw [cL u, cR v] at e
      exact False.elim (sep (a.c_tag u) (d.c_tag (by omega)) e)
    · rw [cR u, cL v] at e
      exact False.elim (sep (a.c_tag v) (d.c_tag (by omega)) e.symm)
    · rw [cR u, cR v] at e
      have := hd.cc _ _ (by omega) (by omega) e
      omega
  · intro i j hi hj o r
    rcases lt_or_ge j n with v | v
    · rw [tL v]
      rcases le_or_gt i n with u | u
      · rw [pL u]; exact ha.pt _ _ u v o r
      · rw [pR u.le]; exact (sep (a.t_tag v r) (d.p_dst (by omega) (by omega) o)).symm
    · rw [tR v]
      rcases lt_or_ge i n with u | u
      · rw [pL u.le]; exact sep (a.p_src u o) (d.t_tag (by omega) r)
      · rw [pR u]; exact hd.pt _ _ (by omega) (by omega) o r
  · intro i j hi hj o
    rcases lt_or_ge j n with v | v
    · rw [cL v]
      rcases le_or_gt i n with u | u
      · rw [pL u]; exact ha.pc _ _ u v o
      · rw [pR u.le]; exact (sep (a.c_tag v) (d.p_dst (by omega) (by omega) o)).symm
    · rw [cR v]
      rcases lt_or_ge i n with u | u
      · rw [pL u.le]; exact sep (a.p_src u o) (d.c_tag (by omega))
      · rw [pR u]; exact hd.pc _ _ (by omega) (by omega) o
  · intro i j hi hj o
    rcases lt_or_ge i n with u | u <;> rcases lt_or_ge j n with v | v
    · rw [tL u, cL v]; exact ha.tc _ _ u v o
    · rw [tL u, cR v]; exact sep (a.t_tag u o) (d.c_tag (by omega))
    · rw [tR u, cL v]; exact (sep (a.c_tag v) (d.t_tag (by omega) o)).symm
    · rw [tR u, cR v]; exact hd.tc _ _ (by omega) (by omega) o
  · intro i hi o
    rcases lt_or_ge i n with u | u
    · rw [pL u.le]; exact ha.p_car i u.le o
    · rw [pR u]; exact (avoid_carriers ..).mp (hd.p_car _ (by omega) o)
  · intro i hi o
    rcases lt_or_ge i n with u | u
    · rw [tL u]; exact ha.t_car i u o
    · rw [tR u]; exact (avoid_carriers ..).mp (hd.t_car _ (by omega) o)
  · intro i hi
    rcases lt_or_ge i n with u | u
    · rw [cL u]; exact ha.c_car i u
    · rw [cR u]; exact (avoid_carriers ..).mp (hd.c_car _ (by omega))

private lemma glue_tags (a d : Tile V) (hn : 0 < n) (l : ℕ) :
    (a.glue d n).tags (n+l) false ⊆ a.tags n false ∪ d.tags l false := by
  intro w hw
  rcases mem_union.mp hw with hw | hw
  · change w ∈ bank ((a.glue d n).p 0) at hw
    rw [glue_start _ _ hn] at hw
    exact mem_union_left _ (mem_union_left _ hw)
  · rcases mem_union.mp (glue_core a d n l hw) with ha | hd
    · exact mem_union_left _ (mem_union_right _ ha)
    · exact mem_union_right _ hd

/-! ## Traversal of a cycle -/

private def entry (L M : V) (k : ℕ) (b : Bool) := if b then carrier L M k else L

private lemma entry_flip (L M : V) (k : ℕ) (b : Bool) :
    carrier (entry L M k b) (entry M L k b) k = entry L M k (!b) := by
  cases b <;> by_cases h : k%2 = 0 <;> simp [entry, carrier, h]

private lemma orient {a : Tile V} (h : a.Valid G L M k) (b : Bool) :
    ∃ r : Tile V, r.Valid G (entry L M k b) (entry M L k b) k ∧
      r.p 0 = a.side k b ∧ r.p k = a.side k (!b) ∧ r.tags k false ⊆ a.tags k b := by
  cases b
  · exact ⟨a, h, rfl, rfl, Subset.rfl⟩
  · refine ⟨a.rev k, rev_valid h, rev_start .., rev_end .., ?_⟩
    exact union_subset_union Subset.rfl (rev_core a k)

/-- Traverse the suffix starting at a positive index `i`. Its final bank
is the source bank of arc zero, so it too is separate from each arc being
added at the front. -/
private lemma suffix (hk : 0 < k) (hm : 2 ≤ m) [NeZero (2*m)]
    (a : Fin (2*m) → Tile V) (b : Fin (2*m) → Bool)
    (h : ∀ i, (a i).Valid G L M k)
    (halt : ∀ i, (!(b i)) = b (i+1))
    (hadj : ∀ i, (a i).side k (!(b i)) = (a (i+1)).side k (b (i+1)))
    (hd : ∀ i j, i ≠ j → Disjoint ((a i).tags k (b i)) ((a j).tags k (b j)))
    (q : ℕ) (i : Fin (2*m)) (hi : 0 < i.val) (hq : i.val+q = 2*m) :
    ∃ z : Tile V, z.Valid G (entry L M k (b i)) (entry M L k (b i)) (q*k) ∧
      z.p 0 = (a i).side k (b i) ∧ z.p (q*k) = (a 0).side k (b 0) ∧
      ∀ w ∈ z.tags (q*k) false, ∃ j, i.val ≤ j.val ∧ w ∈ (a j).tags k (b j) := by
  induction q generalizing i with
  | zero => omega
  | succ q ih =>
    obtain ⟨r, hr, hr0, hr1, hrt⟩ := orient (h i) (b i)
    rw [hadj] at hr1
    have hone : (1 : Fin (2*m)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    by_cases hq0 : q = 0
    · subst q
      have hlast : i+1 = 0 := by
        apply Fin.ext
        rw [Fin.val_add, hone, show i.val+1 = 2*m by omega, Nat.mod_self, Fin.val_zero]
      rw [hlast] at hr1
      rw [Nat.one_mul]
      exact ⟨r, hr, hr0, hr1, fun _ hw => ⟨i, le_rfl, hrt hw⟩⟩
    have hstep : (i+1).val = i.val+1 := by
      rw [Fin.val_add, hone, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨z, hz, hz0, hz1, hzt⟩ := ih (i+1) (by omega) (by omega)
    have hsep : Disjoint (r.tags k false) (z.tags (q*k) true) := by
      refine disjoint_left.mpr ?_
      intro w hrw hzw
      rcases mem_union.mp hzw with hw | hw
      · change w ∈ bank (z.p (q*k)) at hw
        rw [hz1] at hw
        exact disjoint_left.mp (hd i 0 (by rintro rfl; simp at hi)) (hrt hrw) (mem_union_left _ hw)
      · obtain ⟨j, hj, hjw⟩ := hzt w (mem_union_right _ hw)
        exact disjoint_left.mp (hd i j (by omega)) (hrt hrw) hjw
    rw [← halt i, ← entry_flip L M, ← entry_flip M L] at hz
    rw [Nat.succ_mul, Nat.add_comm]
    refine ⟨r.glue z k, glue_valid hr hz (hr1.trans hz0.symm) hsep,
      (glue_start r z hk).trans hr0, (glue_end r z k (q*k)).trans hz1, ?_⟩
    intro w hw
    rcases mem_union.mp (glue_tags r z hk (q*k) hw) with hw | hw
    · exact ⟨i, le_rfl, hrt hw⟩
    · obtain ⟨j, hj, hjw⟩ := hzt w hw
      exact ⟨j, by omega, hjw⟩

end Tile

theorem tile_detour (hk : 0 < k) (hm : 2 ≤ m) [NeZero (2*m)]
    (a : Fin (2*m) → Tile V) (b : Fin (2*m) → Bool)
    (h : ∀ i, (a i).Valid G L M k)
    (halt : ∀ i, (!(b i)) = b (i+1))
    (hadj : ∀ i, (a i).side k (!(b i)) = (a (i+1)).side k (b (i+1)))
    (hd : ∀ i j, i ≠ j → Disjoint ((a i).tags k (b i)) ((a j).tags k (b j))) :
    ∃ z : Tile V, z.Valid G L M ((2*m-1)*k) ∧ z.p 0 = (a 0).p 0 ∧
      z.p ((2*m-1)*k) = (a 0).p k ∧
      (∀ w ∈ z.core ((2*m-1)*k), ∃ i, i ≠ 0 ∧ w ∈ (a i).tags k (b i)) := by
  have hone : (1 : Fin (2*m)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  obtain ⟨z, hz, hz0, hz1, hzt⟩ := Tile.suffix hk hm a b h halt hadj hd (2*m-1) 1
    (by omega) (by omega)
  have hb : b 1 = !(b 0) := by simpa using (halt 0).symm
  have hs : (a 1).side k (b 1) = (a 0).side k (!(b 0)) := by simpa using (hadj 0).symm
  rw [hb] at hz
  rw [hs] at hz0
  have hcore : ∀ w ∈ z.core ((2*m-1)*k), ∃ i, i ≠ 0 ∧ w ∈ (a i).tags k (b i) := by
    intro w hw
    obtain ⟨i, hi, hiw⟩ := hzt w (mem_union_right _ hw)
    exact ⟨i, by rintro rfl; rw [hone, Fin.val_zero] at hi; omega, hiw⟩
  cases h0 : b 0 with
  | true =>
    rw [h0] at hz hz0 hz1
    exact ⟨z, hz, hz0, hz1, hcore⟩
  | false =>
    rw [h0] at hz hz0 hz1
    have hpar : ((2*m-1)*k)%2 = k%2 := by
      rw [Nat.mul_mod, show (2*m-1)%2 = 1 by omega]
      simp
    have hentry (U W : V) :
        carrier (Tile.entry U W k (!false)) (Tile.entry W U k (!false)) ((2*m-1)*k) = U := by
      by_cases hp : k%2 = 0 <;> simp [Tile.entry, carrier, hpar, hp]
    have hv := Tile.rev_valid hz
    rw [hentry, hentry] at hv
    exact ⟨z.rev _, hv, (Tile.rev_start ..).trans hz1, (Tile.rev_end ..).trans hz0,
      fun w hw => hcore w (Tile.rev_core _ _ hw)⟩

/-! ## Greedy assembly of the letters -/

/-- Each letter can charge some set of vertices, of size at most `9*k`.
To choose the fifteen letters disjointly it suffices to be able to avoid the
charges of at most fourteen previous choices. -/
private lemma choose_letters (d : Tile V) (k : ℕ) (cost : Letter → Tile V → Finset V)
    (P : Letter → Tile V → Prop) (bound : ∀ s z, (cost s z).card ≤ 9*k)
    (fresh : ∀ s (E : Finset V), E.card ≤ 14*(9*k) →
      ∃ z, P s z ∧ Disjoint (cost s z) E) :
    ∃ f : Letter → Tile V, (∀ s, P s (f s)) ∧
      ∀ s t, s ≠ t → Disjoint (cost s (f s)) (cost t (f t)) := by
  have aux (I : Finset Letter) :
      ∃ f : Letter → Tile V, (∀ s ∈ I, P s (f s)) ∧
        ∀ s ∈ I, ∀ t ∈ I, s ≠ t → Disjoint (cost s (f s)) (cost t (f t)) := by
    induction I using Finset.induction_on with
    | empty => exact ⟨fun _ => d, by simp⟩
    | insert s I hs ih =>
      obtain ⟨f, hf, hd⟩ := ih
      let E := I.biUnion fun t => cost t (f t)
      have he : E.card ≤ 14*(9*k) := by
        have hI := card_le_univ (insert s I)
        rw [card_insert_of_notMem hs, show Fintype.card Letter = 15 by decide] at hI
        refine (card_biUnion_le_card_mul I _ (9*k) (fun t _ => bound t (f t))).trans ?_
        exact Nat.mul_le_mul_right _ (by omega)
      obtain ⟨z, hz, hd'⟩ := fresh s E he
      have hsep := (disjoint_biUnion_right _ I (fun t => cost t (f t))).mp hd'
      let g := Function.update f s z
      have gs : g s = z := Function.update_self ..
      have gt (t : Letter) (ht : t ∈ I) : g t = f t :=
        Function.update_of_ne (ne_of_mem_of_not_mem ht hs) _ _
      refine ⟨g, ?_, ?_⟩
      · intro t ht
        rcases mem_insert.mp ht with rfl | ht
        · rw [gs]; exact hz
        · rw [gt t ht]; exact hf t ht
      · intro t ht0 u hu0 htu
        rcases mem_insert.mp ht0 with rfl | ht <;> rcases mem_insert.mp hu0 with rfl | hu
        · exact False.elim (htu rfl)
        · rw [gs, gt u hu]; exact hsep u hu
        · rw [gt t ht, gs]; exact (hsep t ht).symm
        · rw [gt t ht, gt u hu]; exact hd t ht u hu htu
  obtain ⟨f, hf, hd⟩ := aux univ
  exact ⟨f, fun s => hf s (mem_univ s), fun s t => hd s (mem_univ s) t (mem_univ t)⟩

/-- The two sections have the same terminal bank. Reserve that bank in
advance, and only charge the remaining interior vertices to this letter. -/
private lemma fresh_letter (hn : 0 < n) (hpar : n%2 = l%2) {u v y : Occ → V}
    (F : Finset V) (hu : bank u ⊆ F) (hv : bank v ⊆ F) (huv : Disjoint (bank u) (bank v))
    (hF : F.card + 9*n ≤ 1000*(n+l+1))
    (hr : Robust G L M n (1000*(n+l+1)) u y) (hs : Robust G L M l (1000*(n+l+1)) v y) :
    ∃ z : Tile V, z.Valid G L M (n+l) ∧ z.p 0 = u ∧ z.p (n+l) = v ∧
      Disjoint (z.core (n+l) \ bank y) F := by
  obtain ⟨a, ha, ha0, ha1, hda⟩ := hr F (by omega)
  have hF' : (F ∪ a.core n).card ≤ 1000*(n+l+1) :=
    (card_union_le _ _).trans ((Nat.add_le_add_left (a.core_bound n) _).trans hF)
  obtain ⟨d, hd, hd0, hd1, hdd⟩ := hs (F ∪ a.core n) hF'
  obtain ⟨hdd, hda'⟩ := disjoint_union_right.mp hdd
  have hrev := Tile.rev_valid hd
  have hc (U W : V) : carrier U W l = carrier U W n := by simp [carrier, hpar]
  rw [hc, hc] at hrev
  have hsep : Disjoint (a.tags n false) ((d.rev l).tags l true) := by
    change Disjoint (bank (a.p 0) ∪ a.core n) (bank ((d.rev l).p l) ∪ (d.rev l).core l)
    rw [ha0, Tile.rev_end, hd0, disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨huv, hdd.symm.mono hu (Tile.rev_core ..)⟩,
      hda.mono_right hv, hda'.symm.mono_right (Tile.rev_core ..)⟩
  have hj : a.p n = (d.rev l).p 0 := ha1.trans hd1.symm
  refine ⟨a.glue (d.rev l) n, Tile.glue_valid ha hrev hj hsep,
    (Tile.glue_start _ _ hn).trans ha0, (Tile.glue_end ..).trans ((Tile.rev_end ..).trans hd0), ?_⟩
  refine disjoint_left.mpr ?_
  intro w hw hwF
  obtain ⟨hw, hnot⟩ := mem_sdiff.mp hw
  rcases mem_union.mp (Tile.glue_core _ _ _ _ hw) with hw | hw
  · exact disjoint_left.mp hda hw hwF
  · rcases mem_union.mp hw with hw | hw
    · change w ∈ bank ((d.rev l).p 0) at hw
      rw [Tile.rev_start, hd1] at hw
      exact hnot hw
    · exact disjoint_left.mp hdd (Tile.rev_core _ _ hw) hwF

/-- Join fresh sections with independently elongated lengths. -/
theorem contains_robust {n l : ℕ} (hn : 0 < n) (hl : 0 < l) (hpar : n%2 = l%2)
    (hlm : L ≠ M) (x : Joint → V) (y : Letter → Occ → V)
    (hx : Function.Injective x) (hy : Function.Injective (fun z : Letter × Occ => y z.1 z.2))
    (hxy : ∀ v s o, x v ≠ y s o) (hcar : ∀ v, x v ≠ L ∧ x v ≠ M) (hon : ∀ v, G.Adj L (x v))
    (hr : ∀ s, Robust G L M n (1000*(n+l+1)) (fun o => x (port s false o)) (y s))
    (hs : ∀ s, Robust G L M l (1000*(n+l+1)) (fun o => x (port s true o)) (y s)) :
    Contains G (n+l) := by
  -- Keep all stations and all prescribed meeting banks reserved throughout.
  let B := univ.image x ∪ univ.image (fun p : Letter × Occ => y p.1 p.2)
  have hB : B.card ≤ 121 := by
    refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
    rw [card_univ, card_univ]
    decide
  have hX (v : Joint) : x v ∈ B := mem_union_left _ (mem_image_of_mem x (mem_univ v))
  have hY (s : Letter) : bank (y s) ⊆ B := by
    intro w hw
    obtain ⟨o, rfl⟩ := mem_bank_iff.mp hw
    exact mem_union_right _ (mem_image.mpr ⟨(s,o), mem_univ _, rfl⟩)
  let C (s : Letter) (a : Tile V) := a.core (n+l) \ bank (y s)
  let P (s : Letter) (a : Tile V) := a.Valid G L M (n+l) ∧
    a.p 0 = (fun o => x (port s false o)) ∧ a.p (n+l) = (fun o => x (port s true o)) ∧
    Disjoint (C s a) B
  have bound (s : Letter) (a : Tile V) : (C s a).card ≤ 9*(n+l) :=
    (card_le_card sdiff_subset).trans (a.core_bound _)
  have fresh (s : Letter) (E : Finset V) (he : E.card ≤ 14*(9*(n+l))) :
      ∃ z, P s z ∧ Disjoint (C s z) E := by
    have hends (b : Bool) : bank (fun o => x (port s b o)) ⊆ B ∪ E := by
      intro w hw
      obtain ⟨o, rfl⟩ := mem_bank_iff.mp hw
      exact mem_union_left _ (hX _)
    have hports : Disjoint (bank fun o => x (port s false o)) (bank fun o => x (port s true o)) := by
      refine disjoint_left.mpr ?_
      intro w hw hw'
      obtain ⟨o, rfl⟩ := mem_bank_iff.mp hw
      obtain ⟨r, e⟩ := mem_bank_iff.mp hw'
      have hh : (true,r) = (false,o) := port_injective s (hx e)
      simp at hh
    have hsize : (B ∪ E).card + 9*n ≤ 1000*(n+l+1) := by
      have := card_union_le B E
      omega
    obtain ⟨z, hz, hz0, hz1, hz'⟩ := fresh_letter hn hpar (B ∪ E)
      (hends false) (hends true) hports hsize (hr s) (hs s)
    exact ⟨z, ⟨hz, hz0, hz1, (disjoint_union_right.mp hz').1⟩, (disjoint_union_right.mp hz').2⟩
  obtain ⟨a, ha, hd⟩ := choose_letters ⟨fun _ _ => L, fun _ _ => L, fun _ => L⟩
    (n+l) C P bound fresh
  -- A reserved vertex in a letter's interior can only be its own midpoint.
  have midpoint (s : Letter) {w : V} (hw : (a s).Inner (n+l) w) (hwB : w ∈ B) :
      ∃ o, y s o = w := by
    apply mem_bank_iff.mp
    by_contra hnot
    exact disjoint_left.mp (ha s).2.2.2 (mem_sdiff.mpr ⟨Tile.mem_core.mpr hw, hnot⟩) hwB
  refine ⟨L, M, x, a, hlm, hx, hcar, hon, fun s => (ha s).1,
    fun s o => congrFun (ha s).2.1 o, fun s o => congrFun (ha s).2.2.1 o, ?_, ?_⟩
  · intro s w hw v e
    subst w
    obtain ⟨o, ho⟩ := midpoint s hw (hX v)
    exact hxy v s o ho.symm
  · intro s t hst w hws hwt
    by_cases hwB : w ∈ B
    · obtain ⟨o, ho⟩ := midpoint s hws hwB
      obtain ⟨r, hr⟩ := midpoint t hwt hwB
      have e : (s,o) = (t,r) := hy (ho.trans hr.symm)
      exact hst (congrArg Prod.fst e)
    · have charge (u : Letter) (hw : (a u).Inner (n+l) w) : w ∈ C u (a u) :=
        mem_sdiff.mpr ⟨Tile.mem_core.mpr hw, fun h => hwB (hY u h)⟩
      exact disjoint_left.mp (hd s t hst) (charge s hws) (charge t hwt)

end EP713
