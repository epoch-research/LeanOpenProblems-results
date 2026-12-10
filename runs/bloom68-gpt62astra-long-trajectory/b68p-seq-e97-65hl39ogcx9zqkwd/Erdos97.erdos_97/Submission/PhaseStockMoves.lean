import Submission.PhaseStockState

/-! One-slot transitions. Filling the hole at either endpoint, with either flag,
is the inverse of dropping that outgoing edge from a rich state. -/

namespace Erdos97.Counter.PhaseStock

private def fill (a : Board) (e : Edge) (t b : Bool) : Board :=
  Function.update a e (some (t, b))

private def clear (a : Board) (e : Edge) : Board := Function.update a e none

/-- All terms away from the filled slot cancel. Used for both counts and angles. -/
private theorem sum_fill {M : Type*} [AddCommMonoid M] (F : Edge → Slot → M)
    {a : Board} {e : Edge} (he : a e = none) (hz : F e none = 0) (t b : Bool) :
    ∑ f, F f (fill a e t b f) = ∑ f, F f (a f) + F e (some (t, b)) := by
  have ha := Finset.sum_erase_add Finset.univ (fun f => F f (a f)) (Finset.mem_univ e)
  rw [he, hz, add_zero] at ha
  rw [← Finset.sum_erase_add Finset.univ (fun f => F f (fill a e t b f)) (Finset.mem_univ e), ← ha]
  simp only [fill, Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun f hf => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hf)]

private theorem degree_fill {a : Board} {e : Edge} (he : a e = none) (t b : Bool) (j : I) :
    degree (fill a e t b) j = degree a j + if endpoint e t = j then 1 else 0 := by
  simpa only [degree, owner, Option.some.injEq] using
    sum_fill (fun f v => if owner f v = some j then 1 else (0 : ℕ)) he (by simp [owner]) t b

/-- The degree gained at precisely the chosen endpoint matches the shift in
active label. This equivalence checks legality in both directions. -/
private theorem valid_fill_iff {a : Board} {e : Edge} (he : a e = none) (t b : Bool) :
    Valid (.inl (endpoint e t)) (fill a e t b) ↔ Valid (.inr e) a := by
  constructor
  · intro h
    constructor
    · intro f
      by_cases hf : f = e
      · subst f; simp [he]
      · simpa [fill, Function.update_of_ne hf, Ne.symm hf] using h.empty_iff f
    · intro j
      simpa [degree_fill he] using h.deg_eq j
  · intro h
    constructor
    · intro f
      by_cases hf : f = e
      · subst f; simp [fill]
      · simpa [fill, Function.update_of_ne hf, Ne.symm hf] using h.empty_iff f
    · intro j
      have hj : degree a j = base j := by simpa using h.deg_eq j
      simp [degree_fill he, hj]

/-- Exact weak-minus-rich phase difference, with sign determined by the flag. -/
private theorem move_phase (s : Seed) {a : Board} {e : Edge} (he : a e = none) (t b : Bool) :
    (occ s (.inr e) a).2 - (occ s (.inl (endpoint e t)) (fill a e t b)).2 =
      if b then -(s.ang (.inr e) - s.ang (.inl (endpoint e t)))
      else s.ang (.inr e) - s.ang (.inl (endpoint e t)) := by
  simp only [occ]
  rw [sum_fill (tilt s) he rfl]
  cases b <;> simp [tilt]
  ring

private theorem fwd_fill (s : Seed) {a : Board} {e : Edge} (he : a e = none) (t b : Bool) :
    Fwd s (occ s (.inl (endpoint e t)) (fill a e t b)) (occ s (.inr e) a) := by
  refine ⟨endpoint e t, e, rfl, rfl, endpoint_incident e t, ?_⟩
  cases b
  · exact Or.inl (move_phase s he t false)
  · exact Or.inr (move_phase s he t true)

private theorem drop_outgoing (s : Seed) {a : Board} {j : I} {e : Edge}
    (h : Valid (.inl j) a) (hown : owner e (a e) = some j) :
    Valid (.inr e) (clear a e) ∧ Fwd s (occ s (.inl j) a) (occ s (.inr e) (clear a e)) := by
  cases hv : a e with
  | none => simp [hv, owner] at hown
  | some v =>
    obtain ⟨t, b⟩ := v
    have ht : endpoint e t = j := by simpa only [hv, owner, Option.some.injEq] using hown
    subst j
    have he : clear a e e = none := Function.update_self ..
    have hfill : fill (clear a e) e t b = a := by
      rw [fill, clear, Function.update_idem, ← hv, Function.update_eq_self]
    have hiff := valid_fill_iff he t b
    rw [hfill] at hiff
    exact ⟨hiff.mp h, by simpa only [hfill] using fwd_fill s he t b⟩

private def outgoing (a : Board) (j : I) : Finset Edge :=
  Finset.univ.filter fun e => owner e (a e) = some j

private theorem rich_four (s : Seed) {a : Board} {j : I} (h : Valid (.inl j) a) :
    ∃ f : Fin 4 → Occ, Function.Injective f ∧
      ∀ k, f k ∈ points s ∧ Linked s (occ s (.inl j) a) (f k) := by
  have hcard : 4 ≤ (outgoing a j).card := by
    rw [outgoing, Finset.card_filter, ← degree, h.deg_eq j, if_pos rfl]
    have hb := base_ge j
    omega
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 4) (β := ↥(outgoing a j))
    (by simpa only [Fintype.card_fin, Fintype.card_coe] using hcard)
  refine ⟨fun k => occ s (.inr (pick k).val) (clear a (pick k).val), ?_, ?_⟩
  · intro k m heq
    apply pick.injective
    apply Subtype.ext
    exact Sum.inr.inj (congrArg Prod.fst heq)
  · intro k
    have hown : owner (pick k).val (a (pick k).val) = some j :=
      (Finset.mem_filter.mp (pick k).property).2
    obtain ⟨hw, hf⟩ := drop_outgoing s h hown
    exact ⟨occ_mem hw, Or.inl hf⟩

/-- A weak state's four rich returns, indexed by (endpoint, flag). -/
private noncomputable def restored (s : Seed) (a : Board) (e : Edge) (p : Bool × Bool) : Occ :=
  occ s (.inl (endpoint e p.1)) (fill a e p.1 p.2)

private theorem sign_injective {x : ℝ} (hx : x ≠ 0) :
    Function.Injective (fun b : Bool => if b then -x else x) := by
  intro b c h
  cases b <;> cases c
  · rfl
  · change x = -x at h
    exact (hx (by linarith only [h])).elim
  · change -x = x at h
    exact (hx (by linarith only [h])).elim
  · rfl

private theorem restored_injective (s : Seed) {a : Board} {e : Edge} (he : a e = none) :
    Function.Injective (restored s a e) := by
  rintro ⟨t, b⟩ ⟨t', b'⟩ h
  have hl : endpoint e t = endpoint e t' := Sum.inl.inj (congrArg Prod.fst h)
  obtain rfl := endpoint_injective e hl
  have hd := congrArg (fun p : Occ => (occ s (.inr e) a).2 - p.2) h
  have hs := (move_phase s he t b).symm.trans (hd.trans (move_phase s he t b'))
  have hn := sub_ne_zero.mpr (s.apart (endpoint e t) e (endpoint_incident e t))
  have hb : b = b' := sign_injective hn hs
  cases hb
  rfl

private theorem weak_four (s : Seed) {a : Board} {e : Edge} (h : Valid (.inr e) a) :
    ∃ f : Fin 4 → Occ, Function.Injective f ∧
      ∀ k, f k ∈ points s ∧ Linked s (occ s (.inr e) a) (f k) := by
  have he := (h.empty_iff e).mpr rfl
  let idx : Fin 4 ≃ Bool × Bool := Fintype.equivOfCardEq (by decide)
  refine ⟨restored s a e ∘ idx, (restored_injective s he).comp idx.injective, ?_⟩
  intro k
  exact ⟨occ_mem ((valid_fill_iff he (idx k).1 (idx k).2).mpr h),
    Or.inr (fwd_fill s he (idx k).1 (idx k).2)⟩

theorem valid_four (s : Seed) {l : Label} {a : Board} (h : Valid l a) :
    ∃ f : Fin 4 → Occ, Function.Injective f ∧
      ∀ k, f k ∈ points s ∧ Linked s (occ s l a) (f k) := by
  cases l with
  | inl j => exact rich_four s h
  | inr e => exact weak_four s h

end Erdos97.Counter.PhaseStock
