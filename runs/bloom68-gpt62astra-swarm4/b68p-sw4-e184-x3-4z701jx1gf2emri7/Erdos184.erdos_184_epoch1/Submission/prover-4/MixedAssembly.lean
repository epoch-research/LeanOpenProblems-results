import Submission.Blueprint

/-! Assembly of local blueprints by concatenating their frame lists. Costs for frame
count, mass and load add, while anchor and block bounds are local to a single frame. -/
namespace E184.Mixed

/-- Change the per-hole predicate and relax per-frame and price bounds. -/
theorem widen {E : Edges} {ok ok' : Hole → Prop} {p p' m u b b' g g' : ℕ}
    (B : Blueprint E ok p m u b g) (h : ∀ j, ok j → ok' j)
    (hp : p ≤ p') (hb : b ≤ b') (hg : g ≤ g') : Nonempty (Blueprint E ok' p' m u b' g') :=
  ⟨{ fs := B.fs, valid := B.valid, tiles := B.tiles, good := fun f hf j hj => h j (B.good f hf j hj),
     price := B.price.trans hp, mass := B.mass, load := B.load,
     anchors := fun f hf j hj => (B.anchors f hf j hj).trans hb,
     block := fun f hf => (B.block f hf).trans hg }⟩

private theorem load_flatMap {α : Type*} (s : List α) (fs : α → List Frame) (z : ℕ) :
    FramesLoad (s.flatMap fs) z = (s.map (fun i => FramesLoad (fs i) z)).sum := by
  induction s with
  | nil => rfl
  | cons i s ih => simp only [List.flatMap_cons, FramesLoad, List.flatMap_append,
      List.count_append, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]

/-- A list of disjoint regions with local blueprints is itself a blueprint. No inhabitant
or witness is needed for an index not occurring in `s`. -/
theorem assemble {α : Type*} {s : List α} {e : α → Edges} {E : Edges} {ok : Hole → Prop}
    {price mass : α → ℕ} {τ b g p m u : ℕ} (tile : Tiles (s.map e) E)
    (cert : ∀ i ∈ s, Nonempty (Blueprint (e i) ok (price i) (mass i) τ b g))
    (hp : (s.map price).sum ≤ p) (hm : (s.map mass).sum ≤ m) (hu : s.length * τ ≤ u) :
    Nonempty (Blueprint E ok p m u b g) := by
  classical
  let A i (hi : i ∈ s) := Classical.choice (cert i hi)
  let fs i := if hi : i ∈ s then (A i hi).fs else []
  have at_i {i : α} (hi : i ∈ s) : fs i = (A i hi).fs := dif_pos hi
  have member {f : Frame} (hf : f ∈ s.flatMap fs) : ∃ i, ∃ hi : i ∈ s, f ∈ (A i hi).fs := by
    obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp hf
    exact ⟨i, hi, at_i hi ▸ h⟩
  refine ⟨{ fs := s.flatMap fs, valid := ?_, tiles := ?_, good := ?_, price := ?_,
            mass := ?_, load := ?_, anchors := ?_, block := ?_ }⟩
  · intro f hf
    obtain ⟨i, hi, h⟩ := member hf
    exact (A i hi).valid f h
  · rw [List.map_flatMap]
    exact tile.flatMap (fun i hi => at_i hi ▸ (A i hi).tiles)
  · intro f hf
    obtain ⟨i, hi, h⟩ := member hf
    exact (A i hi).good f h
  · rw [List.length_flatMap]
    exact (List.sum_le_sum (fun i hi => at_i hi ▸ (A i hi).price)).trans hp
  · rw [List.flatMap_assoc, List.length_flatMap]
    exact (List.sum_le_sum (fun i hi => at_i hi ▸ (A i hi).mass)).trans hm
  · intro z
    rw [load_flatMap]
    calc _ ≤ (s.map (fun _ => τ)).sum := List.sum_le_sum (fun i hi => at_i hi ▸ (A i hi).load z)
         _ = s.length * τ := by simp
         _ ≤ _ := hu
  · intro f hf
    obtain ⟨i, hi, h⟩ := member hf
    exact (A i hi).anchors f h
  · intro f hf
    obtain ⟨i, hi, h⟩ := member hf
    exact (A i hi).block f h

private theorem sum_floor {α : Type*} (s : List α) (m : α → ℕ) (L : ℕ) :
    (s.map (fun i => m i / L)).sum ≤ (s.map m).sum / L := by
  induction s with
  | nil => simp
  | cons i s ih => exact (Nat.add_le_add_left ih _).trans (Nat.div_add_div_le_add_div ..)

/-- Sum local prices before relaxing constants; in particular all the quotients
charge to a *single* floor of the total edge count. -/
theorem price_bound {α : Type*} {s : List α} {m core : α → ℕ} {S n M : ℕ} (τ L : ℕ)
    (hc : (s.map core).sum = S) (hn : s.length ≤ n) (hm : (s.map m).sum ≤ M) :
    (s.map (fun i => 8*core i + 8*(τ+1) + 2*(m i / L))).sum ≤
      8*S + 20*n*(τ+1) + 6*(M/L) := by
  have hf := (sum_floor s m L).trans (Nat.div_le_div_right hm)
  calc
    _ = 8*S + s.length*(8*(τ+1)) + 2*(s.map (fun i => m i / L)).sum := by
      rw [List.sum_map_add, List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left _ _ 2, hc]
      simp
    _ ≤ 8*S + n*(8*(τ+1)) + 2*(M/L) := by gcongr
    _ ≤ _ := by rw [← Nat.mul_assoc n, Nat.mul_comm n 8]; gcongr <;> decide

end E184.Mixed
