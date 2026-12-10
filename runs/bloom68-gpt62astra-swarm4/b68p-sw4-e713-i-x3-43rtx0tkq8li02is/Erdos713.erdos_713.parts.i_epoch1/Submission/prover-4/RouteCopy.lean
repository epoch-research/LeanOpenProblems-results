import Submission.RoutingDefs

/-! Building the fan copy from a layout and independently allocated rooted patches. -/

namespace Erdos713.Routing
open Erdos713.Fan SimpleGraph Finset
set_option backward.isDefEq.respectTransparency false

namespace CopyProof

abbrev Site := Spot Row (Col ⊕ Line)
abbrev Slot (r : ℕ) := OddSlot ⊕ EvenSlot r

def ctr : Bundle → Site
  | .inl row => .crow row
  | .inr b => .ccol (.inl b)

def anc : Bundle → Site
  | .inl row => .arow row
  | .inr b => .acol (.inl b)

def terminal : OddSlot → Site
  | .flag f => .port f.val.1 (.inr f.val.2)
  | .guard g => .port g.val.1 (.inl g.val.2)
  | .w₀ => .pivot

def boss {r : ℕ} : Slot r → Bundle
  | .inl o => o.owner
  | .inr e => .inr (colOf e.1)

def source {r : ℕ} : Slot r → Site
  | .inl o => terminal o
  | .inr e => terminal (.guard e.1)

/-- Only these three kinds of patch labels are private; both roots are layout spots. -/
inductive Interior (r : ℕ) where
  | left (i : Fin (width r))
  | right (j : Fin (width r))
  | wit (e : Edge (width r)) (k : Fin (m r))

def tag {r : ℕ} : Interior r → Piece (width r) (m r)
  | .left i => ltg (some i)
  | .right j => rtg (some j)
  | .wit e k => wtg e k

lemma tag_inj {r : ℕ} : Function.Injective (@tag r) := by
  intro a b h
  cases a <;> cases b <;> simp_all [tag, ltg, rtg, wtg]

abbrev Addr (r : ℕ) := Site ⊕ (Slot r × Interior r)

section Packing

variable {W : Type} {X : Finset W} {p : W → W} {U : W → Finset W}
variable (H : SimpleGraph W) (Q : Layout Row (Col ⊕ Line) X p U) {r : ℕ}

abbrev Parcel (s : Slot r) := Σ Z : Finset W, Patch H (width r) (m r)
  (Q.f (ctr (boss s))) (Q.f (anc (boss s))) (Q.f (source s)) Z
abbrev Family (r : ℕ) := (s : Slot r) → Parcel H Q s

def read (D : Family H Q r) : Addr r → W
  | .inl v => Q.f v
  | .inr (s,a) => (D s).2.f (tag a)

variable {H}

lemma center_mem (B : Bundle) : Q.f (ctr B) ∈ X := by
  cases B with
  | inl row => exact Q.row_mem row
  | inr b => exact Q.col_mem (.inl b)

lemma anchor_eq (B : Bundle) : Q.f (anc B) = p (Q.f (ctr B)) := by
  cases B with
  | inl row => exact Q.row_anc row
  | inr b => exact Q.col_anc (.inl b)

lemma source_mem (s : Slot r) : Q.f (source s) ∈ U (Q.f (ctr (boss s))) := by
  rcases s with (f|g|_)|e
  · exact Q.left_mem _ _
  · exact Q.left_mem _ _
  · exact Q.piv_mem _
  · exact Q.right_mem _ _

/-- Draw the patches one at a time. A draw avoids the *whole* layout and the
whole images of earlier draws, but the cleanness guarantee is used only for
interior labels. Thus many even slots can use the same source. -/
lemma pack [DecidableEq W]
    (hbank : ∀ x ∈ X, ∀ b ∈ U x, Bank H (width r) (m r) (budget r) x (p x) b) :
    ∃ D : Family H Q r, Function.Injective (read H Q D) := by
  classical
  have draw (s : Slot r) (Z : Finset W) (hZ : Z.card ≤ budget r) :
      Nonempty (Patch H (width r) (m r) (Q.f (ctr (boss s)))
        (Q.f (anc (boss s))) (Q.f (source s)) Z) := by
    rw [anchor_eq]
    exact hbank _ (center_mem Q _) _ (source_mem Q s) Z hZ
  have aux (I : Finset (Slot r)) : ∃ D : Family H Q r,
      (∀ s ∈ I, ∀ a z, (D s).2.f (tag a) ≠ Q.f z) ∧
      (∀ s ∈ I, ∀ t ∈ I, s ≠ t → ∀ a b, (D s).2.f (tag a) ≠ (D t).2.f (tag b)) := by
    induction I using Finset.induction_on with
    | empty => exact ⟨fun s ↦ ⟨∅, (draw s ∅ (by simp)).some⟩, by simp, by simp⟩
    | @insert s I hs ih =>
      obtain ⟨D, away, sep⟩ := ih
      let used := fun t ↦ univ.map (D t).2.f
      let Z := univ.map Q.f ∪ I.biUnion used
      have hI : I.card ≤ Fintype.card OddSlot + Fintype.card (EvenSlot r) + 1 := by
        have hh := I.card_le_univ
        rw [Fintype.card_sum] at hh
        omega
      have hZ : Z.card ≤ budget r := calc
        _ ≤ (univ.map Q.f).card + (I.biUnion used).card := card_union_le ..
        _ ≤ Fintype.card Site + I.card * Fintype.card (Piece (width r) (m r)) := by
          simp only [card_map, card_univ, Nat.add_le_add_iff_left]
          exact card_biUnion_le_card_mul I used _ (by simp [used])
        _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hI) _
      obtain ⟨P⟩ := draw s Z hZ
      have clean (a : Interior r) : P.f (tag a) ∉ Z := by
        apply P.clean
        · cases a <;> simp [tag, ltg, rtg, wtg]
        · cases a <;> simp [tag, ltg, rtg, wtg]
      have fresh (t) (ht : t ∈ I) (a b : Interior r) : P.f (tag a) ≠ (D t).2.f (tag b) := by
        intro he
        apply clean a
        rw [he]
        exact mem_union_right _ (mem_biUnion.mpr ⟨t, ht, mem_map.mpr ⟨_, mem_univ _, rfl⟩⟩)
      refine ⟨Function.update D s ⟨Z,P⟩, ?_, ?_⟩
      · intro t ht a z
        rcases mem_insert.mp ht with rfl | ht
        · rw [Function.update_self]
          intro he
          exact clean a (he ▸ mem_union_left _ (mem_map.mpr ⟨z,mem_univ _,rfl⟩))
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem ht hs)]
          exact away t ht a z
      · intro u hu v hv hn a b
        by_cases hus : u = s
        · subst u
          have hvI := mem_of_mem_insert_of_ne hv hn.symm
          rw [Function.update_self, Function.update_of_ne hn.symm]
          exact fresh _ hvI a b
        · by_cases hvs : v = s
          · subst v
            have huI := mem_of_mem_insert_of_ne hu hus
            rw [Function.update_of_ne hus, Function.update_self]
            exact (fresh _ huI b a).symm
          · rw [Function.update_of_ne hus, Function.update_of_ne hvs]
            exact sep u (mem_of_mem_insert_of_ne hu hus) v (mem_of_mem_insert_of_ne hv hvs) hn a b
  obtain ⟨D, away, sep⟩ := aux univ
  refine ⟨D, ?_⟩
  rintro (z|⟨s,a⟩) (z'|⟨t,b⟩) h
  · exact congrArg Sum.inl (Q.f.injective h)
  · exact (away t (mem_univ _) b z h.symm).elim
  · exact (away s (mem_univ _) a z' h).elim
  · by_cases he : s = t
    · subst t
      have hab := tag_inj ((D s).2.f.injective h)
      cases hab
      rfl
    · exact (sep s (mem_univ _) t (mem_univ _) he a b h).elim

end Packing

section Addresses

variable {r : ℕ}

/-- Two disjoint ranges on the right; the left only uses the low range and the tip. -/
def lo (i : Fin r) : Fin (width r) := ⟨i.val, by have := i.isLt; unfold width; omega⟩
def hi (i : Fin r) : Fin (width r) := ⟨r+i.val, by have := i.isLt; unfold width; omega⟩
def tip (r : ℕ) : Fin (width r) := ⟨r, by unfold width; omega⟩

@[simp] lemma lo_inj {i j : Fin r} : lo i = lo j ↔ i = j := by simp [lo, Fin.ext_iff]
@[simp] lemma hi_inj {i j : Fin r} : hi i = hi j ↔ i = j := by simp [hi, Fin.ext_iff]
@[simp] lemma lo_ne_hi (i j : Fin r) : lo i ≠ hi j := by
  intro he
  have hh := congrArg Fin.val he
  change i.val = r + j.val at hh
  omega
@[simp] lemma hi_ne_lo (i j : Fin r) : hi i ≠ lo j := (lo_ne_hi j i).symm
@[simp] lemma lo_ne_tip (i : Fin r) : lo i ≠ tip r := Fin.ne_of_lt i.isLt
@[simp] lemma tip_ne_lo (i : Fin r) : tip r ≠ lo i := (lo_ne_tip i).symm

def oddLayer (l : Fin 2) (i : Fin r) : Interior r :=
  if l = 0 then .right (lo i) else .left (lo i)

def evenLayer (l : Fin 3) (i : Fin r) : Interior r :=
  if l = 0 then .right (lo i) else if l = 1 then .left (lo i) else .right (hi i)

def cloneAddr : Clone r → Addr r
  | .anchor B => .inl (anc B)
  | .odd o => .inl (terminal o)
  | .even e => .inr (.inr e, .left (tip r))
  | .olayer o l i => .inr (.inl o, oddLayer l i)
  | .elayer e l i => .inr (.inr e, evenLayer l i)

-- Three forms of an edge of the patch's grid; the missing root-root pair is never used.
def startEdge {M : ℕ} (j : Fin M) : Edge M := ⟨(none, some j), Or.inr (by simp)⟩
def endEdge {M : ℕ} (i : Fin M) : Edge M := ⟨(some i, none), Or.inl (by simp)⟩
def innerEdge {M : ℕ} (i j : Fin M) : Edge M := ⟨(some i, some j), Or.inl (by simp)⟩

def portSlot : Port r → Slot r
  | .ostart o _ | .omid o .. | .oend o _ => .inl o
  | .estart e _ | .emid e .. | .eend e _ => .inr e

def portEdge : Port r → Edge (width r)
  | .ostart _ i | .estart _ i => startEdge (lo i)
  | .omid _ i j => innerEdge (lo j) (lo i)
  | .oend _ i => endEdge (lo i)
  | .emid _ l i j => if l = 0 then innerEdge (lo j) (lo i) else innerEdge (lo i) (hi j)
  | .eend _ i => innerEdge (tip r) (hi i)

def rightAddr (hm : m₀ r ≤ m r) : Right r → Addr r
  | .center B => .inl (ctr B)
  | .line l => .inl (.ccol (.inr l))
  | .fan e k => .inr (.inr e, .wit (endEdge (tip r)) (k.castLE hm))
  | .loc q k => .inr (portSlot q, .wit (portEdge q) k)

def addr (hm : m₀ r ≤ m r) : V r → Addr r := Sum.elim cloneAddr (rightAddr hm)

lemma cloneAddr_inj : Function.Injective (@cloneAddr r) := by
  intro a b h
  rcases a with B|o|e|⟨s,l,i⟩|⟨e,l,i⟩ <;>
    rcases b with B'|o'|e'|⟨s',l',i'⟩|⟨e',l',i'⟩ <;> simp [cloneAddr] at h ⊢
  all_goals (try cases B) <;> (try cases B') <;> (try cases o) <;> (try cases o')
  all_goals (try fin_cases l) <;> (try fin_cases l')
  all_goals simp_all [anc, terminal, oddLayer, evenLayer, Subtype.ext_iff, Prod.ext_iff]

lemma port_inj (p q : Port r) : portSlot p = portSlot q → portEdge p = portEdge q → p = q := by
  rcases p with ⟨o,i⟩|⟨o,i,j⟩|⟨o,i⟩|⟨e,i⟩|⟨e,l,i,j⟩|⟨e,i⟩ <;>
    rcases q with ⟨o',i'⟩|⟨o',i',j'⟩|⟨o',i'⟩|⟨e',i'⟩|⟨e',l',i',j'⟩|⟨e',i'⟩ <;> simp [portSlot]
  all_goals (try fin_cases l) <;> (try fin_cases l')
  all_goals simp [portEdge, startEdge, innerEdge, endEdge] <;> tauto

lemma rightAddr_inj (hm : m₀ r ≤ m r) : Function.Injective (rightAddr hm) := by
  intro a b h
  rcases a with B|x|⟨e,k⟩|⟨q,k⟩ <;> rcases b with B'|y|⟨e',k'⟩|⟨q',k'⟩ <;> simp [rightAddr] at h ⊢
  all_goals first | assumption | exact ⟨port_inj _ _ h.1 h.2.1, h.2.2⟩ | skip
  all_goals (try cases B) <;> (try cases B')
  all_goals (try rcases q with ⟨o,i⟩|⟨o,i,j⟩|⟨o,i⟩|⟨g,i⟩|⟨g,l,i,j⟩|⟨g,i⟩) <;>
    (try rcases q' with ⟨o,i⟩|⟨o,i,j⟩|⟨o,i⟩|⟨g,i⟩|⟨g,l,i,j⟩|⟨g,i⟩)
  all_goals try fin_cases l
  all_goals simp_all [ctr, portSlot, portEdge, endEdge, innerEdge, startEdge]

lemma clone_ne_right (hm : m₀ r ≤ m r) (a : Clone r) (b : Right r) :
    cloneAddr a ≠ rightAddr hm b := by
  rcases a with B|o|e|⟨s,l,i⟩|⟨e,l,i⟩ <;>
    rcases b with B'|x|⟨e',k⟩|⟨q,k⟩ <;> simp [cloneAddr, rightAddr]
  all_goals (try cases B) <;> (try cases B') <;> (try cases o) <;> (try fin_cases l)
  all_goals simp [anc, ctr, terminal, oddLayer, evenLayer]

lemma addr_inj (hm : m₀ r ≤ m r) : Function.Injective (addr hm) := by
  rintro (a|b) (a'|b') h
  · exact congrArg Sum.inl (cloneAddr_inj h)
  · exact (clone_ne_right hm a b' h).elim
  · exact (clone_ne_right hm a' b h.symm).elim
  · exact congrArg Sum.inr (rightAddr_inj hm h)

end Addresses

section Verification

variable {r : ℕ}

/-- Interpret a side coordinate, identifying its zero (root) with the corresponding layout spot. -/
def onLeft (s : Slot r) : Side (width r) → Addr r
  | none => .inl (anc (boss s))
  | some i => .inr (s, .left i)

def onRight (s : Slot r) : Side (width r) → Addr r
  | none => .inl (source s)
  | some j => .inr (s, .right j)

variable {W : Type} {H : SimpleGraph W} {X : Finset W} {p : W → W} {U : W → Finset W}
variable (Q : Layout Row (Col ⊕ Line) X p U) (D : Family H Q r)

lemma read_left (s : Slot r) (i : Side (width r)) :
    read H Q D (onLeft s i) = (D s).2.f (ltg i) := by
  cases i with
  | none => exact (D s).2.left0.symm
  | some i => rfl

lemma read_right (s : Slot r) (j : Side (width r)) :
    read H Q D (onRight s j) = (D s).2.f (rtg j) := by
  cases j with
  | none => exact (D s).2.right0.symm
  | some j => rfl

lemma nearLeft (s : Slot r) (i : Side (width r)) :
    H.Adj (Q.f (ctr (boss s))) (read H Q D (onLeft s i)) := by
  rw [read_left]; exact (D s).2.leftAdj i

lemma nearRight (s : Slot r) (j : Side (width r)) :
    H.Adj (Q.f (ctr (boss s))) (read H Q D (onRight s j)) := by
  rw [read_right]; exact (D s).2.rightAdj j

lemma firstAt (s : Slot r) (e : Edge (width r)) (k : Fin (m r)) :
    H.Adj (read H Q D (onLeft s e.1.1)) (read H Q D (.inr (s,.wit e k))) := by
  rw [read_left]; exact (D s).2.firstAdj e k

lemma secondAt (s : Slot r) (e : Edge (width r)) (k : Fin (m r)) :
    H.Adj (read H Q D (onRight s e.1.2)) (read H Q D (.inr (s,.wit e k))) := by
  rw [read_right]; exact (D s).2.secondAdj e k

lemma center_anchor
    (hbank : ∀ x ∈ X, ∀ b ∈ U x, Bank H (width r) (m r) (budget r) x (p x) b)
    (B : Bundle) : H.Adj (Q.f (ctr B)) (Q.f (anc B)) := by
  obtain ⟨b,hb⟩ : (U (Q.f (ctr B))).Nonempty := by
    cases B with
    | inl row => exact ⟨_, Q.left_mem row (.inl .w)⟩
    | inr col => exact ⟨_, Q.piv_mem (.inl col)⟩
  obtain ⟨P⟩ := hbank _ (center_mem Q B) b hb ∅ (by simp)
  rw [anchor_eq, ← P.left0]
  exact P.leftAdj none

lemma center_clone (hanc : ∀ B, H.Adj (Q.f (ctr B)) (Q.f (anc B))) (a : Clone r) :
    H.Adj (read H Q D (cloneAddr a)) (Q.f (ctr a.owner)) := by
  apply Adj.symm
  cases a with
  | anchor B => exact hanc B
  | odd o => exact nearRight Q D (.inl o) none
  | even e => exact nearLeft Q D (.inr e) (some (tip r))
  | olayer o l i =>
    fin_cases l
    · exact nearRight Q D (.inl o) (some (lo i))
    · exact nearLeft Q D (.inl o) (some (lo i))
  | elayer e l i =>
    fin_cases l
    · exact nearRight Q D (.inr e) (some (lo i))
    · exact nearLeft Q D (.inr e) (some (lo i))
    · exact nearRight Q D (.inr e) (some (hi i))

/-- Both endpoints of a port are the two sides of its chosen grid edge (in either order). -/
lemma port_adj (q : Port r) (k : Fin (m r)) :
    H.Adj (read H Q D (cloneAddr q.src)) (read H Q D (.inr (portSlot q,.wit (portEdge q) k))) ∧
    H.Adj (read H Q D (cloneAddr q.dst)) (read H Q D (.inr (portSlot q,.wit (portEdge q) k))) := by
  have hL := firstAt Q D (portSlot q) (portEdge q) k
  have hR := secondAt Q D (portSlot q) (portEdge q) k
  cases q with
  | ostart => exact ⟨hL,hR⟩
  | omid => exact ⟨hR,hL⟩
  | oend => exact ⟨hL,hR⟩
  | estart => exact ⟨hL,hR⟩
  | emid e l i j =>
    fin_cases l
    · exact ⟨hR,hL⟩
    · exact ⟨hL,hR⟩
  | eend => exact ⟨hR,hL⟩

lemma map_rel [Fintype W] (hm : m₀ r ≤ m r) (hu : ∀ x ∈ X, U x ⊆ Nbh H x)
    (hanc : ∀ B, H.Adj (Q.f (ctr B)) (Q.f (anc B))) (a : Clone r) (b : Right r) (h : rel a b) :
    H.Adj (read H Q D (cloneAddr a)) (read H Q D (rightAddr hm b)) := by
  cases b with
  | center B =>
    change a.owner = B at h
    subst B
    exact center_clone Q D hanc a
  | line l =>
    rcases h with ⟨f,rfl,rfl⟩ | ⟨_,rfl⟩
    · exact (mem_Nbh.mp (hu _ (Q.col_mem _) (Q.right_mem f.1.1 (.inr f.1.2)))).symm
    · exact (mem_Nbh.mp (hu _ (Q.col_mem _) (Q.piv_mem (.inr l)))).symm
  | fan e k =>
    rcases h with rfl | rfl
    · exact secondAt Q D (.inr e) (endEdge (tip r)) (k.castLE hm)
    · exact firstAt Q D (.inr e) (endEdge (tip r)) (k.castLE hm)
  | loc q k =>
    rcases h with rfl | rfl
    · exact (port_adj Q D q k).1
    · exact (port_adj Q D q k).2

end Verification

end CopyProof

open CopyProof in
theorem contained_of_layout {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} {r : ℕ}
    (hm : m₀ r ≤ m r) {X : Finset W} {p : W → W} {U : W → Finset W}
    (Q : Layout Row (Col ⊕ Line) X p U) (hu : ∀ x ∈ X, U x ⊆ Nbh H x)
    (hbank : ∀ x ∈ X, ∀ b ∈ U x, Bank H (width r) (m r) (budget r) x (p x) b) : G r ⊑ H := by
  obtain ⟨D, hinj⟩ := pack Q hbank
  refine ⟨⟨⟨(read H Q D) ∘ addr hm, ?_⟩, hinj.comp (addr_inj hm)⟩⟩
  rintro (a|b) (a'|b') he
  · simp [G, fromRel] at he
  · exact map_rel Q D hm hu (center_anchor Q hbank) a b' ((adj_lr ..).mp he)
  · exact (map_rel Q D hm hu (center_anchor Q hbank) a' b ((adj_lr ..).mp he.symm)).symm
  · simp [G, fromRel] at he

end Erdos713.Routing
