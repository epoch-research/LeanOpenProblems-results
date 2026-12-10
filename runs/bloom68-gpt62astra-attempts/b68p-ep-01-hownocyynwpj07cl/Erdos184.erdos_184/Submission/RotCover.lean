import Submission.RotPaths

/-! The closed neighborhood of the set of reachable ends is covered by this
set and its predecessor and successor images on the *original* path. -/
namespace EG184.RotProof
noncomputable section
open Finset

variable {E : Edges} {V : Finset ℕ} {m : ℕ} {p q : ℕ → ℕ}

def endIndices (E : Edges) (m : ℕ) (p : ℕ → ℕ) : Finset ℕ :=
  open scoped Classical in (range (m+1)).filter (fun i => ∃ q, Reach E m p q ∧ q m = p i)

def ends (E : Edges) (m : ℕ) (p : ℕ → ℕ) := (endIndices E m p).image p

lemma mem_endIndices {i : ℕ} : i ∈ endIndices E m p ↔
    i ≤ m ∧ ∃ q, Reach E m p q ∧ q m = p i := by
  classical
  simp only [endIndices,mem_filter,mem_range,Nat.lt_succ_iff]

lemma mem_ends {x : ℕ} : x ∈ ends E m p ↔ ∃ q, Reach E m p q ∧ q m = x := by
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_endIndices.mp hi).2
  · rintro ⟨q,hr,rfl⟩
    obtain ⟨i,hi,he⟩ := (hr.occurs _).mp ⟨m,le_rfl,rfl⟩
    exact mem_image.mpr ⟨i,mem_endIndices.mpr ⟨hi,q,hr,he.symm⟩,he⟩

lemma Reach.end_mem (hr : Reach E m p q) : q m ∈ ends E m p := mem_ends.mpr ⟨q,hr,rfl⟩

lemma Reach.next_mem (hr : Reach E m p q) {k : ℕ} (hk : k < m) (he : s(q k,q m) ∈ E) :
    q (k+1) ∈ ends E m p := by
  simpa only [rotate_last hk] using (hr.turn k hk he).end_mem

/-- An undirected edge of the indexed path. -/
def Link (m : ℕ) (p : ℕ → ℕ) (y z : ℕ) : Prop := ∃ i < m, s(y,z) = s(p i,p (i+1))

/-- If neither `y` nor its original path-neighbors are reachable ends,
all reached-path edges at `y` are original. Indeed, the only new edge in a
turn joins the pivot to a reachable end. And `y` cannot be the pivot: its
old successor would then be both an original neighbor and a reachable end. -/
lemma stable_incidence {y : ℕ} (hy : y ∉ ends E m p)
    (hfree : ∀ z, Link m p y z → z ∉ ends E m p) (hr : Reach E m p q) :
    ∀ z, Link m q y z → Link m p y z := by
  induction hr with
  | start => exact fun _ h => h
  | @turn t prev k hk edge ih =>
    rintro z ⟨a,ha,he⟩
    rcases rotate_edge (q := t) (k := k) ha with hn|⟨b,hb,hold⟩
    · rcases Sym2.eq_iff.mp (he.trans hn) with ⟨hyp,_⟩|⟨hyp,_⟩
      · have hlink : Link m t y (t (k+1)) := ⟨k,hk,by rw [hyp]⟩
        exact (hfree _ (ih _ hlink) (prev.next_mem hk edge)).elim
      · exact (hy (hyp ▸ prev.end_mem)).elim
    · exact ih z ⟨b,hb,he.trans hold⟩

lemma neighbor_cover (hp : Path E V m p) (hm : Maximal E V m) (hOn : On E V)
    {r y : ℕ} (hr : r ∈ ends E m p) (he : y ∈ nb E r) :
    y ∈ ends E m p ∨ ∃ z ∈ ends E m p, Link m p y z := by
  classical
  by_cases hy : y ∈ ends E m p
  · exact Or.inl hy
  right
  by_contra hn
  obtain ⟨q,hq,rfl⟩ := mem_ends.mp hr
  obtain ⟨k,hk,rfl⟩ := end_spans (hq.path hp) hm hOn (mem_nb.mp he)
  have hlt : k < m := lt_of_le_of_ne hk (fun h => hy (h ▸ hq.end_mem))
  have hadj : s(q k,q m) ∈ E := Sym2.eq_swap ▸ mem_nb.mp he
  have hlink : Link m q (q k) (q (k+1)) := ⟨k,hlt,rfl⟩
  exact hn ⟨_,hq.next_mem hlt hadj,
    stable_incidence hy (fun z hz hzr => hn ⟨z,hzr,hz⟩) hq _ hlink⟩

def closedEnds (E : Edges) (m : ℕ) (p : ℕ → ℕ) : Finset ℕ :=
  ends E m p ∪ (ends E m p).biUnion (nb E)

lemma mem_closedEnds {y : ℕ} : y ∈ closedEnds E m p ↔
    y ∈ ends E m p ∨ ∃ r ∈ ends E m p, y ∈ nb E r := by
  simp only [closedEnds,mem_union,mem_biUnion]

lemma closed_card (hp : Path E V m p) (hm : Maximal E V m) (hOn : On E V) :
    (closedEnds E m p).card ≤ 3 * (ends E m p).card := by
  let A := endIndices E m p
  let R := ends E m p
  let L := A.image (fun i => p (i-1))
  let H := A.image (fun i => p (i+1))
  have hA : R.card = A.card := by
    apply card_image_of_injOn
    intro i hi j hj he
    exact hp.inj (mem_endIndices.mp hi).1 (mem_endIndices.mp hj).1 he
  have sub : closedEnds E m p ⊆ R ∪ L ∪ H := by
    intro y hy
    have hcover : y ∈ R ∨ ∃ z ∈ R, Link m p y z := by
      rcases mem_closedEnds.mp hy with h|⟨r,hr,he⟩
      · exact Or.inl h
      · exact neighbor_cover hp hm hOn hr he
    rcases hcover with h|⟨z,hz,k,hk,he⟩
    · exact mem_union_left _ (mem_union_left _ h)
    · have idx (i) (hi : i ≤ m) (hiz : z = p i) : i ∈ A :=
        mem_endIndices.mpr ⟨hi,hiz ▸ mem_ends.mp hz⟩
      rcases Sym2.eq_iff.mp he with ⟨hy,hz'⟩|⟨hy,hz'⟩
      · apply mem_union_left; apply mem_union_right
        exact mem_image.mpr ⟨k+1,idx _ (Nat.succ_le_of_lt hk) hz',by simpa using hy.symm⟩
      · apply mem_union_right
        exact mem_image.mpr ⟨k,idx _ hk.le hz',hy.symm⟩
  have hL : L.card ≤ A.card := card_image_le
  have hH : H.card ≤ A.card := card_image_le
  have h₁ := card_union_le R L
  have h₂ := card_union_le (R ∪ L) H
  have h₃ := card_le_card sub
  change _ ≤ 3 * R.card
  omega

end
end EG184.RotProof
