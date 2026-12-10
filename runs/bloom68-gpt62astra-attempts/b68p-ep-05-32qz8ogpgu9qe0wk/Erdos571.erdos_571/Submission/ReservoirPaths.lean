import Submission.PathBase

/-! Elementary counts for the ordered lists used by the reservoir lemma. -/
namespace Ex571.ResCount
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type}

def firstV [Inhabited V] (p : List V) : V := p.head?.getD default
def lastV [Inhabited V] (p : List V) : V := p.getLast?.getD default
def ends [Inhabited V] (p : List V) : V × V := (firstV p, lastV p)

section Ends
variable [Inhabited V] {p : List V}

theorem first_some (h : p ≠ []) : p.head? = some (firstV p) := by
  cases p <;> simp_all [firstV]

theorem last_some (h : p ≠ []) : p.getLast? = some (lastV p) := by
  simp [lastV, List.getLast?_eq_some_getLast h]

theorem cons_tail (h : p ≠ []) : firstV p :: p.tail = p :=
  List.cons_head?_tail (first_some h)

theorem append_last (h : p ≠ []) : p.dropLast ++ [lastV p] = p := by
  obtain ⟨q, hq⟩ := List.getLast?_eq_some_iff.mp (last_some h)
  have hpre : p.dropLast = q := by simpa only [List.dropLast_concat] using congrArg List.dropLast hq
  rw [hpre]; exact hq.symm

theorem first_dropLast (h : 1 < p.length) : firstV p.dropLast = firstV p := by
  simp [firstV, List.head?_dropLast, h]

theorem last_tail (h : 1 < p.length) : lastV p.tail = lastV p := by
  cases p with
  | nil => simp at h
  | cons a t => cases t <;> simp_all [lastV]

theorem adj_first {G : SimpleGraph V} (hc : p.IsChain G.Adj) (hl : 1 < p.length) :
    G.Adj (firstV p) (firstV p.tail) := by
  cases p with
  | nil => simp at hl
  | cons a t =>
    cases t with
    | nil => simp at hl
    | cons b t => exact (List.isChain_cons_cons.mp hc).1

theorem adj_last {G : SimpleGraph V} (hc : p.IsChain G.Adj) (hl : 1 < p.length) :
    G.Adj (lastV p.dropLast) (lastV p) := by
  have hpre : p.dropLast ≠ [] := by simp [List.eq_nil_iff_length_eq_zero]; omega
  have hp : p ≠ [] := by rintro rfl; simp at hl
  simpa only [lastV, List.getLast?_eq_some_getLast hpre, List.getLast?_eq_some_getLast hp,
    Option.getD_some] using hc.rel_getLast_dropLast hpre

end Ends

theorem seg_tail {n : ℕ} {p : List V} (hl : p.length = n+2) : Seg 1 n p = p.tail := by
  rw [Seg, List.drop_one, List.take_of_length_le]; simp [hl]

theorem seg_prefix {n : ℕ} {p : List V} (hl : p.length = n+2) : Seg 0 n p = p.dropLast := by
  simp [Seg, List.dropLast_eq_take, hl]

/-- Lists of walks of a specified length from one vertex (simplicity is not needed). -/
def chains [Fintype V] (G : SimpleGraph V) : ℕ → V → Finset (List V)
  | 0, x => {[x]}
  | n+1, x => (G.neighborFinset x).biUnion fun z => (chains G n z).image (x :: ·)

theorem card_chains [Fintype V] (G : SimpleGraph V) {Δ : ℕ} (hd : ∀ x, G.degree x ≤ Δ)
    (n : ℕ) (x : V) : (chains G n x).card ≤ Δ^n := by
  induction n generalizing x with
  | zero => simp [chains]
  | succ n ih =>
    calc
      _ ≤ (G.neighborFinset x).card * Δ^n := Finset.card_biUnion_le_card_mul _ _ _
        fun z _ => Finset.card_image_le.trans (ih z)
      _ ≤ Δ * Δ^n := Nat.mul_le_mul_right _ (hd x)
      _ = _ := (pow_succ' ..).symm

theorem mem_chains [Fintype V] [Inhabited V] (G : SimpleGraph V) {p : List V} {n : ℕ}
    (hl : p.length = n+1) (hc : p.IsChain G.Adj) : p ∈ chains G n (firstV p) := by
  induction n generalizing p with
  | zero =>
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hl
    simp [chains, firstV]
  | succ n ih =>
    have hlen : 1 < p.length := by omega
    have hp : p ≠ [] := by rintro rfl; simp at hlen
    apply mem_biUnion.mpr
    refine ⟨firstV p.tail, (G.mem_neighborFinset ..).mpr (adj_first hc hlen), ?_⟩
    exact mem_image.mpr ⟨p.tail, ih (by simp [hl]) hc.tail, cons_tail hp⟩

section Split
variable [Fintype V] [Inhabited V] {G : SimpleGraph V} {n B : ℕ} {A : Finset (List V)}

omit [Fintype V] in
/-- Once the second vertex and the two endpoints are fixed, dropping the first vertex
injects into a single light suffix fiber. -/
theorem suffix_bound (hn : 1 ≤ n) (hp : Paths G (n+1) A) (hs : SegBound A (n+1) n B)
    {P : Finset (List V)} (hPA : P ⊆ A) {w : V} (hw : ∀ p ∈ P, firstV p.tail = w)
    (e : V × V) : (P.filter (fun p => ends p = e)).card ≤ B := by
  apply le_trans _ (hs 1 n hn (by omega) le_rfl w e.2)
  apply card_le_card_of_injOn List.tail
  · intro p h
    obtain ⟨hP, he⟩ := mem_filter.mp h
    have hlen := (hp p (hPA hP)).1
    have ht : p.tail ≠ [] := by simp [List.eq_nil_iff_length_eq_zero, hlen]
    change p.tail ∈ Fiber _ _ _
    apply mem_filter.mpr
    refine ⟨mem_image.mpr ⟨p, hPA hP, seg_tail hlen⟩, ?_, ?_⟩
    · rw [first_some ht, hw p hP]
    · rw [last_some ht, last_tail (by omega), ← he]; rfl
  · intro p h q h' heq
    obtain ⟨hpP, ep⟩ := mem_filter.mp h
    obtain ⟨hqP, eq⟩ := mem_filter.mp h'
    have pf := congrArg Prod.fst (ep.trans eq.symm)
    have p0 : p ≠ [] := by have := (hp p (hPA hpP)).1; rintro rfl; simp at this
    have q0 : q ≠ [] := by have := (hp q (hPA hqP)).1; rintro rfl; simp at this
    exact (cons_tail p0).symm.trans ((congrArg₂ List.cons pf heq).trans (cons_tail q0))

/-- All endpoints reached after the fixed second vertex lie in the last-vertex image
of its length-`n` walks. -/
theorem suffix_targets {Δ : ℕ} (hd : ∀ x, G.degree x ≤ Δ) (hp : Paths G (n+1) A)
    {P : Finset (List V)} (hPA : P ⊆ A) {w : V} (hw : ∀ p ∈ P, firstV p.tail = w) :
    ((P.image ends).image Prod.snd).card ≤ Δ^n := by
  apply le_trans _ (card_chains G hd n w)
  apply le_trans _ (Finset.card_image_le (s := chains G n w) (f := lastV))
  apply card_le_card
  intro y hy
  obtain ⟨e, he, rfl⟩ := mem_image.mp hy
  obtain ⟨p, hP, rfl⟩ := mem_image.mp he
  obtain ⟨hl, _, hc⟩ := hp p (hPA hP)
  refine mem_image.mpr ⟨p.tail, ?_, last_tail (by omega)⟩
  rw [← hw p hP]
  exact mem_chains G (by simp [hl]) hc.tail

/-- Pigeonhole both the second vertex and the final color. The color refinement costs
only a factor of two and will make the two sides of the final reservoir disjoint. -/
theorem through_second {d Δ Z M : ℕ} (hn : 1 ≤ n) (hd : ∀ x, G.degree x ≤ Δ)
    (c : V → Bool) (hp : Paths G (n+1) A) (hs : SegBound A (n+1) n B) (hr : Rich A M)
    (ha : Fintype.card V * d^(n+1) < Z*A.card) :
    ∃ (w : V) (b : Bool) (E : Finset (V × V)),
      d^(n+1) < (2*Z*B)*E.card ∧ (E.image Prod.snd).card ≤ Δ^n ∧
      ∀ e ∈ E, G.Adj w e.1 ∧ c e.2 = b ∧ M ≤ (Fiber A e.1 e.2).card := by
  let key (p : List V) := (firstV p.tail, c (lastV p))
  let bucket (i : V × Bool) := A.filter fun p => key p = i
  obtain ⟨⟨w, b⟩, _, hmax⟩ := univ.exists_max_image (fun i => (bucket i).card) univ_nonempty
  let P := bucket (w,b)
  have hcount : A.card ≤ P.card * (univ : Finset (V × Bool)).card :=
    card_le_mul_card_image_of_maps_to (fun p _ => mem_univ (key p)) _ hmax
  have hlarge : d^(n+1) < 2*Z*P.card := by
    apply Nat.lt_of_mul_lt_mul_left (a := Fintype.card V)
    exact ha.trans_le ((Nat.mul_le_mul_left Z hcount).trans_eq (by simp; ring))
  have hPA : P ⊆ A := filter_subset ..
  have hkey (p : List V) (h : p ∈ P) : key p = (w,b) := (mem_filter.mp h).2
  have hw (p : List V) (h : p ∈ P) : firstV p.tail = w := congrArg Prod.fst (hkey p h)
  let E := P.image ends
  have hBE : P.card ≤ B*E.card := card_le_mul_card_image P B
    fun e _ => suffix_bound hn hp hs hPA hw e
  refine ⟨w, b, E, hlarge.trans_le ((Nat.mul_le_mul_left _ hBE).trans_eq (by ac_rfl)),
    suffix_targets hd hp hPA hw, ?_⟩
  intro e he
  obtain ⟨p, hP, rfl⟩ := mem_image.mp he
  obtain ⟨hl, _, hc⟩ := hp p (hPA hP)
  have hp0 : p ≠ [] := by rintro rfl; simp at hl
  refine ⟨?_, congrArg Prod.snd (hkey p hP), hr p (hPA hP) _ _ (first_some hp0) (last_some hp0)⟩
  rw [← hw p hP]
  exact (adj_first hc (by omega)).symm

end Split

/-- Amplify the retained pairs using the full fibers in `A`, not only paths through `w`. -/
theorem rich_mass [Inhabited V] (A : Finset (List V)) (T : Finset (V × V)) {M : ℕ}
    (hr : ∀ e ∈ T, M ≤ (Fiber A e.1 e.2).card) :
    M*T.card ≤ (A.filter (fun p => ends p ∈ T)).card := by
  apply mul_card_image_le_card_of_maps_to (f := ends) (fun p hp => (mem_filter.mp hp).2)
  intro e he
  apply (hr e he).trans (card_le_card ?_)
  intro p hp
  obtain ⟨hA, hx, hy⟩ := mem_filter.mp hp
  have hp' : ends p = e := by simp [ends, firstV, lastV, hx, hy]
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hA, hp' ▸ he⟩, hp'⟩

end
end Ex571.ResCount
