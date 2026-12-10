import Submission.PureCubeCover
import Submission.PureCubeCuts

/-! Refutation checker. Its state consists of an upset of forced gaps, a
downset of forced non-gaps, an upper tail mask and a scalar tail budget.
`block` is proof by contradiction: in a strict violation the displayed gap
up-cone could not fit. A diagonal cut only uses cells already proved outside. -/
namespace Erdos1020.Blocks.Cube.Pure
open Finset Mixed

structure Prices where
  n : ℕ
  mask : ℕ → ℕ
  value : ℕ → ℕ

def size64 (m : ℕ) := (m &&& allTails) % 65535
def size256 (m : ℕ) := (m &&& allCells) % 65535
lemma size64_eq (m) : size64 m = pop 64 m := by rw [pop,top_tails]; rfl
lemma size256_eq (m) : size256 m = pop 256 m := by rw [pop,top_cells]; rfl

def Meets (pr : Prices) := ∀ j < pr.n, ∀ k < 56, size64 (pr.mask j &&& caps k) ≤ pr.value j

/-- Codes 0 and 1 use respectively the universal 37 and the bare mask size.
For higher codes, the price of a larger envelope is available after a subset test. -/
def cost (pr : Prices) (u j : ℕ) :=
  if j = 0 then 37 else if j = 1 then size64 u else
  let k := j-2
  if k < pr.n && sub (u &&& allTails) (pr.mask k) then pr.value k else 37

private theorem pop_le {u w : ℕ} (h : ∀ a < 64, has u a → has w a) : pop 64 u ≤ pop 64 w := by
  simp only [pop_eq _ _ (by decide : 64 < 65535)]
  apply card_le_card; intro a ha; obtain ⟨ht,hu⟩ := mem_idx.mp ha; exact mem_idx.mpr ⟨ht,h a ht hu⟩
lemma cost_ok {pr : Prices} (ok : Meets pr) {G M} (v : Valid G M) {u : ℕ} (hu : Upper M u) (i : Fin 4) (j : ℕ) :
    (M i).card ≤ cost pr (slice u i) j := by
  obtain ⟨k,hk,hsh⟩ := covered v i
  have h := upper_count hu i hsh
  unfold cost; split
  · exact card37 v i
  split
  · rw [size64_eq]; exact h.trans (pop_le (fun _ _ hh => (has_and.mp hh).1))
  dsimp only; split
  next ht =>
    obtain ⟨hn,hs⟩ := Bool.and_eq_true_iff.mp ht
    apply h.trans (le_trans _ (size64_eq _ ▸ ok _ (of_decide_eq_true hn) k hk))
    apply pop_le; intro a ha hh; obtain ⟨hi,hm⟩ := has_and.mp hh
    have ht : has allTails a := top_tails ▸ has_mask.mpr ⟨ha,rfl⟩
    exact has_and.mpr ⟨sub_has hs (has_and.mpr ⟨hi,ht⟩),hm⟩
  next => exact card37 v i

def total (pr : Prices) (u k : ℕ) := cost pr u (k%4096) + cost pr (u >>> 1024) ((k >>> 12)%4096) +
  cost pr (u >>> 2048) ((k >>> 24)%4096) + cost pr (u >>> 3072) ((k >>> 36)%4096)
lemma total_ok {pr : Prices} (ok : Meets pr) {G M} (v : Valid G M) {u : ℕ} (hu : Upper M u) (k : ℕ) :
    ∑ i, (M i).card ≤ total pr u k := by
  rw [Fin.sum_univ_four]; unfold total
  have h0 := cost_ok ok v hu 0 (k%4096)
  simpa [slice] using Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 (cost_ok ok v hu 1 ((k >>> 12)%4096)))
    (cost_ok ok v hu 2 ((k >>> 24)%4096))) (cost_ok ok v hu 3 ((k >>> 36)%4096))

structure State where
  g : ℕ
  h : ℕ
  u : ℕ
  p : ℕ
structure Holds (G : Finset Cell) (M : Fin 4 → Finset Tail) (s : State) : Prop where
  lo : Lower G s.g
  old : Outside G s.h
  hi : Upper M s.u
  price : ∑ i, (M i).card ≤ s.p

def pay (pr : Prices) (s : State) (k : ℕ) := {s with p := total pr s.u k}
def noCell (s : State) (x : ℕ) := {s with h := s.h ||| tables.dn x}
def yesCell (s : State) (x : ℕ) := {s with g := s.g ||| tables.up x, u := s.u &&& tables.free x}
def del (s : State) (t : ℕ) := {s with u := s.u &&& tables.keep t}

/-- Little-endian instruction stream: `00 txy` uses three byte operands,
`01 x` blocks a single gap by cost, `10 k` quotes four envelope prices. -/
def steps (pr : Prices) : ℕ → ℕ → State → Option State
  | 0, w, s => if w = 0 then some s else none
  | n+1,w,s =>
    if w = 0 then some s else
    if w%4 = 0 then
      let t := (w >>> 2)%256; let x := (w >>> 10)%256; let y := (w >>> 18)%256
      if canCut tables s.h t x y then steps pr n (w >>> 26) (del s t) else none
    else if w%4 = 1 then
      let x := (w >>> 2)%256
      if 81*s.p ≤ 148*size256 (s.g ||| tables.up x) then steps pr n (w >>> 10) (noCell s x) else none
    else steps pr n (w >>> 50) (pay pr s (w >>> 2))

abbrev Target (G : Finset Cell) (M : Fin 4 → Finset Tail) := 81*(∑ i, (M i).card) ≤ 148*G.card
lemma noCell_ok {G M} (v : Valid G M) {s : State} (hs : Holds G M s) {x : ℕ} (hx : x < 256)
    (hg : cell x ∉ G) : Holds G M (noCell s x) :=
  ⟨hs.lo,outside_add tables_ok v hs.old hx hg,hs.hi,hs.price⟩
lemma yesCell_ok {G M} (v : Valid G M) {s : State} (hs : Holds G M s) {x : ℕ} (hx : x < 256)
    (hg : cell x ∈ G) : Holds G M (yesCell s x) :=
  ⟨lower_add tables_ok v hs.lo hx hg,hs.old,upper_gap tables_ok v hs.hi hx hg,hs.price⟩
lemma by_budget {G M} (v : Valid G M) {s : State} (hs : Holds G M s) (bad : ¬Target G M)
    {x : ℕ} (hx : x < 256) (h : 81*s.p ≤ 148*size256 (s.g ||| tables.up x)) : cell x ∉ G := by
  intro hg; apply bad
  rw [size256_eq] at h
  exact (Nat.mul_le_mul_left _ hs.price).trans (h.trans (Nat.mul_le_mul_left _ (lower_count (lower_add tables_ok v hs.lo hx hg))))

theorem steps_ok {pr : Prices} (ok : Meets pr) {G M} (v : Valid G M) (bad : ¬Target G M)
    {s r : State} (hs : Holds G M s) {n w : ℕ} (h : steps pr n w s = some r) : Holds G M r := by
  induction n generalizing w s with
  | zero => rw [steps] at h; split at h <;> simp_all
  | succ n ih =>
    rw [steps] at h; split at h
    · simp_all
    split at h
    · dsimp only at h; split at h
      next hc =>
        exact ih (s := del s ((w >>> 2)%256)) ⟨hs.lo,hs.old,upper_cut tables_ok v hs.hi (Nat.mod_lt _ (by decide))
          (cut_sound tables_ok v hs.old (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hc),hs.price⟩ h
      next => contradiction
    split at h
    · dsimp only at h; split at h
      next hh => exact ih (noCell_ok v hs (Nat.mod_lt _ (by decide)) (by_budget v hs bad (Nat.mod_lt _ (by decide)) hh)) h
      next => contradiction
    · exact ih (s := pay pr s (w >>> 2)) ⟨hs.lo,hs.old,hs.hi,total_ok ok v hs.hi _⟩ h

inductive Cert where
  | done
  | split (x : ℕ) (l r : Cert)
  | batch (n w : ℕ) (next : Cert)

def replay (pr : Prices) : Cert → State → Bool
  | .done,s => 81*s.p ≤ 148*size256 s.g
  | .split x l r,s => x < 256 && replay pr l (noCell s x) && replay pr r (yesCell s x)
  | .batch n w c,s => match steps pr n w s with
    | none => false
    | some r => replay pr c r

theorem replay_ok {pr : Prices} (ok : Meets pr) {G M} (v : Valid G M) (c : Cert) {s : State}
    (hs : Holds G M s) (h : replay pr c s) : Target G M := by
  by_contra bad
  induction c generalizing s with
  | done =>
    have hh : 81*s.p ≤ 148*size256 s.g := of_decide_eq_true h
    rw [size256_eq] at hh
    exact bad ((Nat.mul_le_mul_left _ hs.price).trans (hh.trans (Nat.mul_le_mul_left _ (lower_count hs.lo))))
  | split x l r il ir =>
    simp only [replay,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hg : cell x ∈ G
    · exact ir (yesCell_ok v hs h.1.1 hg) h.2
    · exact il (noCell_ok v hs h.1.1 hg) h.1.2
  | batch n w c ih =>
    rw [replay] at h; split at h
    · contradiction
    next eq => exact ih (steps_ok ok v bad hs eq) h

end Erdos1020.Blocks.Cube.Pure
