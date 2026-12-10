import Submission.Stages

/-! Quotient trails keep the ID of each physical segment, independently of its
orientation and of its two labels. In particular this is a multigraph with loops. -/
namespace EG184.Lifting
open Finset

abbrev Segs := Finset (Path ℕ)

structure Arc where
  seg : Path ℕ
  back : Bool

def Arc.src (e : Arc) : ℕ := if e.back then e.seg.last else e.seg.first
def Arc.dst (e : Arc) : ℕ := if e.back then e.seg.first else e.seg.last

lemma Arc.src_mem (e : Arc) : e.src ∈ e.seg.ends := by cases e with | mk p b => cases b <;> simp [Arc.src, Path.ends]
lemma Arc.dst_mem (e : Arc) : e.dst ∈ e.seg.ends := by cases e with | mk p b => cases b <;> simp [Arc.dst, Path.ends]
lemma Arc.end_cases {e : Arc} {v : ℕ} (h : v ∈ e.seg.ends) : v = e.src ∨ v = e.dst := by
  cases e with | mk p b => cases b <;> simpa [Arc.src, Arc.dst, Path.ends, or_comm] using h

/-- A nonempty sequence of distinct IDs and its walk on the labels. Only the
first `n` arcs and the first `n+1` junctions are specified. -/
structure Trail (lab : ℕ → Block) (Q : Segs) where
  n : ℕ
  pos : 0 < n
  arc : ℕ → Arc
  node : ℕ → Block
  mem : ∀ i, i < n → (arc i).seg ∈ Q
  inj : ∀ i, i < n → ∀ j, j < n → (arc i).seg = (arc j).seg → i = j
  step : ∀ i, i < n → lab (arc i).src = node i ∧ lab (arc i).dst = node (i+1)

variable {lab : ℕ → Block} {Q R : Segs}

open scoped Classical in
noncomputable def ids (f : ℕ → Arc) (n : ℕ) : Segs := (range n).image fun i => (f i).seg

lemma mem_ids {f : ℕ → Arc} {n : ℕ} {p : Path ℕ} : p ∈ ids f n ↔ ∃ i < n, (f i).seg = p := by
  classical simp [ids]

lemma card_ids {f : ℕ → Arc} {n : ℕ}
    (hi : ∀ i, i < n → ∀ j, j < n → (f i).seg = (f j).seg → i = j) : (ids f n).card = n := by
  classical
  rw [ids, card_image_of_injOn (fun _ h _ h' eq => hi _ (mem_range.mp h) _ (mem_range.mp h') eq), card_range]

noncomputable abbrev Trail.used (T : Trail lab Q) : Segs := ids T.arc T.n
lemma Trail.card_used (T : Trail lab Q) : T.used.card = T.n := card_ids T.inj
lemma Trail.used_sub (T : Trail lab Q) : T.used ⊆ Q := by
  intro p hp; obtain ⟨i, hi, rfl⟩ := mem_ids.mp hp; exact T.mem i hi
lemma Trail.bound (T : Trail lab Q) : T.n ≤ Q.card := T.card_used ▸ card_le_card T.used_sub

def Trail.mono (T : Trail lab Q) (hs : Q ⊆ R) : Trail lab R :=
  { T with mem := fun i hi => hs (T.mem i hi) }

def Trail.one (lab : ℕ → Block) (Q : Segs) (e : Arc) (he : e.seg ∈ Q) : Trail lab Q where
  n := 1
  pos := by decide
  arc := fun _ => e
  node := fun i => if i = 0 then lab e.src else lab e.dst
  mem := fun _ _ => he
  inj := by omega
  step := by
    intro i hi
    obtain rfl : i = 0 := by omega
    simp

def Trail.slice (T : Trail lab Q) (i d : ℕ) (hd : 0 < d) (hh : i+d ≤ T.n) : Trail lab Q where
  n := d
  pos := hd
  arc := fun j => T.arc (i+j)
  node := fun j => T.node (i+j)
  mem := fun j hj => T.mem _ (by omega)
  inj := by intro j hj k hk eq; have := T.inj _ (by omega) _ (by omega) eq; omega
  step := by intro j hj; exact T.step (i+j) (by omega)

def CycleAt (lab : ℕ → Block) (Q : Segs) (a : Block) : Prop :=
  ∃ T : Trail lab Q, T.node 0 = a ∧ T.node T.n = a

lemma CycleAt.mono {a : Block} (h : CycleAt lab Q a) (hs : Q ⊆ R) : CycleAt lab R a := by
  obtain ⟨T,h₀,hn⟩ := h; exact ⟨T.mono hs,h₀,hn⟩

lemma Trail.return_to (T : Trail lab Q) {i : ℕ} (hi : i < T.n) (he : T.node i = T.node T.n) :
    CycleAt lab Q (T.node T.n) := by
  refine ⟨T.slice i (T.n-i) (by omega) (by omega), ?_, ?_⟩
  · simpa [Trail.slice] using he
  · change T.node (i+(T.n-i)) = _; congr 1; omega

open scoped Classical in
/-- Splice by concatenation at a common junction. IDs in the second trail
are drawn from the complement of the entire first trail. -/
theorem Trail.concat (S : Trail lab Q) (T : Trail lab (Q \ S.used)) (h : S.node S.n = T.node 0) :
    ∃ U : Trail lab Q, U.n = S.n+T.n ∧ U.node 0 = S.node 0 ∧ U.node U.n = T.node T.n := by
  classical
  let arc i := if i < S.n then S.arc i else T.arc (i-S.n)
  let node i := if i < S.n then S.node i else T.node (i-S.n)
  have hleft {i} (hi : i ≤ S.n) : node i = S.node i := by
    rcases lt_or_eq_of_le hi with hi | rfl <;> simp [node, *]
  have hright {i} (hi : S.n ≤ i) : node i = T.node (i-S.n) := by simp [node, Nat.not_lt.mpr hi]
  have fresh {i j} (hi : i < S.n) (hj : j < T.n) : (S.arc i).seg ≠ (T.arc j).seg := by
    intro eq; exact (mem_sdiff.mp (T.mem j hj)).2 (mem_ids.mpr ⟨i,hi,eq⟩)
  let U : Trail lab Q := {
    n := S.n + T.n
    pos := by have := S.pos; omega
    arc := arc
    node := node
    mem := by
      intro i hi; by_cases hh : i < S.n
      · simpa [arc,hh] using S.mem i hh
      · simpa [arc,hh] using (mem_sdiff.mp (T.mem (i-S.n) (by omega))).1
    inj := by
      intro i hi j hj eq
      by_cases h₁ : i < S.n <;> by_cases h₂ : j < S.n <;> simp only [arc,h₁,h₂,if_true,if_false] at eq
      · exact S.inj i h₁ j h₂ eq
      · exact (fresh h₁ (by omega) eq).elim
      · exact (fresh h₂ (by omega) eq.symm).elim
      · have := T.inj _ (by omega) _ (by omega) eq; omega
    step := by
      intro i hi; by_cases hh : i < S.n
      · rw [hleft (by omega : i ≤ S.n), hleft (by omega : i+1 ≤ S.n)]
        simpa [arc,hh] using S.step i hh
      · rw [hright (by omega : S.n ≤ i), hright (by omega : S.n ≤ i+1)]
        have eq : i+1-S.n = i-S.n+1 := by omega
        simpa [arc,hh,eq] using T.step (i-S.n) (by omega) }
  exact ⟨U,rfl,hleft (Nat.zero_le _),by simp [U,node]⟩

/-- Maximize length under an arbitrary predicate on quotient trails. -/
theorem longest {pred : Trail lab Q → Prop} (hex : ∃ T, pred T) :
    ∃ S, pred S ∧ ∀ T, pred T → T.n ≤ S.n := by
  classical
  let N := (range (Q.card+1)).filter fun k => ∃ T, pred T ∧ T.n = k
  have hN {T : Trail lab Q} (hT : pred T) : T.n ∈ N := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le T.bound),T,hT,rfl⟩
  obtain ⟨T,hT⟩ := hex
  have hn : N.Nonempty := ⟨_, hN hT⟩
  obtain ⟨S,hS,hs⟩ := (mem_filter.mp (N.max'_mem hn)).2
  exact ⟨S,hS,fun V hV => hs ▸ N.le_max' _ (hN hV)⟩

open scoped Classical in
/-- If no nonempty closed trail exists then a longest open trail ends at a
leaf: no unused ID can extend it, and a second used incidence would cut off
a nonempty closed suffix. Peel this leaf and its unique segment together. -/
theorem forest_size (Q : Segs) (labels : Family) (lab : ℕ → Block)
    (hl : ∀ p ∈ Q, ∀ x ∈ p.ends, lab x ∈ labels)
    (hn : ∀ a, ¬ CycleAt lab Q a) : Q.card ≤ labels.card := by
  classical
  by_cases hQ : Q.Nonempty
  · obtain ⟨p,hp⟩ := hQ
    obtain ⟨T,_,hmax⟩ := longest (pred := fun _ : Trail lab Q => True)
      ⟨Trail.one lab Q ⟨p,false⟩ hp,trivial⟩
    let v := T.node T.n
    let k := T.n-1
    have hpos := T.pos
    have hk : k < T.n := by dsimp [k]; omega
    have hlast : k+1 = T.n := by dsimp [k]; omega
    let z := (T.arc k).seg
    have hz : z ∈ Q := T.mem k hk
    have hv : v ∈ labels := by
      change T.node T.n ∈ labels
      rw [← hlast, ← (T.step k hk).2] -- expose the last endpoint
      exact hl z hz _ (T.arc k).dst_mem
    have leaf (q : Path ℕ) (hq : q ∈ Q) (x : ℕ) (hx : x ∈ q.ends) (he : lab x = v) : q = z := by
      have hqu : q ∈ T.used := by
        by_contra hu
        obtain ⟨e,hs,hd⟩ : ∃ e : Arc, e.seg = q ∧ lab e.src = v := by
          rcases (show x = q.first ∨ x = q.last by simpa [Path.ends] using hx) with rfl | rfl
          · exact ⟨⟨q,false⟩,rfl,he⟩
          · exact ⟨⟨q,true⟩,rfl,he⟩
        let W := Trail.one lab (Q \ T.used) e (hs ▸ mem_sdiff.mpr ⟨hq, hu⟩)
        obtain ⟨U,hU,_,_⟩ := T.concat W (by simpa [W, Trail.one] using hd.symm)
        have := hmax U trivial; change U.n = T.n+1 at hU; omega
      obtain ⟨i,hi,hiQ⟩ := mem_ids.mp hqu
      by_cases hik : i = k
      · subst i; exact hiQ.symm
      have hi' : i+1 < T.n := by omega
      have hxe : x ∈ (T.arc i).seg.ends := hiQ ▸ hx
      rcases (T.arc i).end_cases hxe with hx' | hx'
      · exact (hn v (T.return_to hi ((T.step i hi).1.symm.trans (hx' ▸ he)))).elim
      · exact (hn v (T.return_to hi' ((T.step i hi).2.symm.trans (hx' ▸ he)))).elim
    have hf := forest_size (Q.erase z) (labels.erase v) lab (by
      intro q hq x hx; obtain ⟨hne,hq⟩ := mem_erase.mp hq
      exact mem_erase.mpr ⟨fun h => hne (leaf q hq x hx h),hl q hq x hx⟩)
      (fun a h => hn a (h.mono (erase_subset ..)))
    rw [card_erase_of_mem hz, card_erase_of_mem hv] at hf
    have := card_pos.mpr (show labels.Nonempty from ⟨v,hv⟩); omega
  · simp [not_nonempty_iff_eq_empty.mp hQ]
termination_by Q.card
decreasing_by exact card_erase_lt_of_mem hz

end EG184.Lifting
