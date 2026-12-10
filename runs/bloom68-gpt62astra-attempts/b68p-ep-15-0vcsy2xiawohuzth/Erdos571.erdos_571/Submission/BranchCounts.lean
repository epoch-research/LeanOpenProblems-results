import Submission.BranchInterfaces

/-! Counts of ordered simple paths by deleting or adjoining an endpoint. -/

noncomputable section
namespace Erdos571.Branch

open Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {D : ℕ}

private theorem path_init {j : ℕ} {w : Word V (j+1)} (hw : IsPath G w) :
    IsPath G (Fin.init w) :=
  ⟨hw.1.comp (Fin.castSucc_injective _), fun i => hw.2 i.castSucc⟩

private theorem path_tail {j : ℕ} {w : Word V (j+1)} (hw : IsPath G w) :
    IsPath G (Fin.tail w) :=
  ⟨hw.1.comp (Fin.succ_injective _), fun i => hw.2 i.succ⟩

private theorem eq_of_init_last {j : ℕ} {u v : Word V (j+1)}
    (h : Fin.init u = Fin.init v) (hz : u (Fin.last _) = v (Fin.last _)) : u = v := by
  funext i
  exact Fin.lastCases hz (fun k => congrFun h k) i

private theorem eq_of_tail_zero {j : ℕ} {u v : Word V (j+1)}
    (h : Fin.tail u = Fin.tail v) (hz : u 0 = v 0) : u = v := by
  funext i
  exact Fin.cases hz (fun k => congrFun h k) i

private theorem path_cons {j : ℕ} {w : Word V j} {x : V} (hw : IsPath G w)
    (ha : G.Adj x (w 0)) (hf : x ∉ Set.range w) : IsPath G (Fin.cons x w : Word V (j+1)) := by
  refine ⟨Fin.cons_injective_of_injective hf hw.1, ?_⟩
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ] using ha
  | succ i => simpa only [Fin.castSucc_succ, Fin.cons_succ] using hw.2 i

variable [Fintype V]

private theorem mem_paths_iff {j : ℕ} {w : Word V j} :
    w ∈ paths G j ↔ IsPath G w := by simp [paths]

private theorem card_neighbors (G : SimpleGraph V) (x : V) :
    (G.neighborFinset x).card = degree G x := by
  rw [degree, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
  rfl

/-- In a fiber of `drop`, the omitted vertex identifies the original object.
If it must neighbor a vertex of the remaining object, the fiber has size at most `D`. -/
private theorem count_drop {α β : Type} (hD : Bounded G D) {A : Finset α} {B : Finset β}
    (drop : α → β) (omitted : α → V) (tip : β → V)
    (recover : ∀ {a b}, drop a = drop b → omitted a = omitted b → a = b)
    (h : ∀ a ∈ A, drop a ∈ B ∧ G.Adj (tip (drop a)) (omitted a)) :
    A.card ≤ B.card * D := by
  rw [Nat.mul_comm]
  apply card_le_mul_card_image_of_maps_to (fun a ha => (h a ha).1) D
  intro b _
  calc
    _ ≤ (G.neighborFinset (tip b)).card := by
      apply card_le_card_of_injOn omitted
      · intro a ha
        obtain ⟨ha, hd⟩ := mem_filter.mp ha
        exact (G.mem_neighborFinset _ _).mpr (hd ▸ (h a ha).2)
      · intro a ha a' ha' heq
        exact recover ((mem_filter.mp ha).2.trans (mem_filter.mp ha').2.symm) heq
    _ ≤ D := (card_neighbors G _).le.trans (hD _)

private theorem count_init (hD : Bounded G D) {j : ℕ}
    {P : Word V (j+1) → Prop} {Q : Word V j → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ v, P v → Q (Fin.init v)) :
    ((paths G (j+1)).filter P).card ≤ ((paths G j).filter Q).card * D := by
  apply count_drop hD (fun v => Fin.init v) (fun v => v (Fin.last _)) (fun w => w (Fin.last _))
    eq_of_init_last
  intro v hv
  obtain ⟨hv, hp⟩ := mem_filter.mp hv
  have hw := mem_paths_iff.mp hv
  exact ⟨mem_filter.mpr ⟨mem_paths_iff.mpr (path_init hw), h v hp⟩, hw.2 (Fin.last j)⟩

private theorem count_tail (hD : Bounded G D) {j : ℕ}
    {P : Word V (j+1) → Prop} {Q : Word V j → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ v, P v → Q (Fin.tail v)) :
    ((paths G (j+1)).filter P).card ≤ ((paths G j).filter Q).card * D := by
  apply count_drop hD (fun v => Fin.tail v) (fun v => v 0) (fun w => w 0) eq_of_tail_zero
  intro v hv
  obtain ⟨hv, hp⟩ := mem_filter.mp hv
  have hw := mem_paths_iff.mp hv
  exact ⟨mem_filter.mpr ⟨mem_paths_iff.mpr (path_tail hw), h v hp⟩, (hw.2 0).symm⟩

/-- With `k` edges outside the prescribed segment, peel one endpoint not in it. -/
private theorem segment_count (hD : Bounded G D) {j : ℕ} (w : Word V j) (k : ℕ) :
    ∀ s (hs : s+j ≤ j+k),
      ((paths G (j+k)).filter (fun v => subWord v s j hs = w)).card ≤ D^k := by
  induction k with
  | zero =>
    intro s hs
    obtain rfl : s = 0 := by omega
    rw [pow_zero]
    apply card_le_one.mpr
    intro u hu v hv
    have hu' := (mem_filter.mp hu).2
    have hv' := (mem_filter.mp hv).2
    funext i
    have e (a : Word V j) : subWord a 0 j hs i = a i := congrArg a (Fin.ext (Nat.zero_add _))
    exact (e u).symm.trans ((congrFun (hu'.trans hv'.symm) i).trans (e v))
  | succ k ih =>
    intro s hs
    rw [pow_succ]
    cases s with
    | zero =>
      have hs' : 0+j ≤ j+k := by omega
      exact (count_init hD (P := fun v => subWord v 0 j hs = w)
        (Q := fun v => subWord v 0 j hs' = w) (fun _ hv => hv)).trans
          (Nat.mul_le_mul_right D (ih 0 hs'))
    | succ s =>
      have hs' : s+j ≤ j+k := by omega
      refine (count_tail hD (P := fun v => subWord v (s+1) j hs = w)
        (Q := fun v => subWord v s j hs' = w) ?_).trans (Nat.mul_le_mul_right D (ih s hs'))
      intro v hv
      calc
        subWord (Fin.tail v) s j hs' = subWord v (s+1) j hs := by
          funext i
          apply congrArg v
          apply Fin.ext
          change s + i.val + 1 = (s+1) + i.val
          omega
        _ = w := hv

private theorem extend_count (hD : Bounded G D) (t s j : ℕ) (hs : s+j ≤ t) (w : Word V j) :
    ((paths G t).filter (fun v => subWord v s j hs = w)).card ≤ D^(t-j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ t by omega)
  simpa using segment_count hD w k s hs

private theorem start_count (hD : Bounded G D) (j : ℕ) (x : V) :
    ((paths G j).filter (fun w => w 0 = x)).card ≤ D^j := by
  have hs : 0+0 ≤ j := Nat.zero_le _
  calc
    _ ≤ ((paths G j).filter (fun v => subWord v 0 0 hs = fun _ => x)).card := by
      apply card_le_card
      intro v hv
      obtain ⟨hv, hx⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨hv, ?_⟩
      funext i
      fin_cases i
      exact hx
    _ ≤ _ := by simpa using extend_count hD j 0 0 hs (fun _ => x)

private theorem hit_count (hD : Bounded G D) (j : ℕ) (x z : V) :
    ∀ i : Fin (j+1), i.val ≠ 0 →
      ((paths G j).filter (fun w => w 0 = x ∧ w i = z)).card ≤ D^(j-1) := by
  induction j with
  | zero => intro i hi; omega
  | succ j ih =>
    intro i
    cases i using Fin.lastCases with
    | last =>
      intro _
      calc
        _ ≤ ((paths G j).filter (fun w => w 0 = x)).card := by
          apply card_le_card_of_injOn (fun v => Fin.init v)
          · intro v hv
            obtain ⟨hv, hx, _⟩ := mem_filter.mp hv
            exact mem_filter.mpr ⟨mem_paths_iff.mpr (path_init (mem_paths_iff.mp hv)), hx⟩
          · intro u hu v hv h
            exact eq_of_init_last h ((mem_filter.mp hu).2.2.trans (mem_filter.mp hv).2.2.symm)
        _ ≤ _ := by simpa using start_count hD j x
    | cast i =>
      intro hi
      have hi' : i.val ≠ 0 := hi
      calc
        _ ≤ ((paths G j).filter (fun w => w 0 = x ∧ w i = z)).card * D :=
          count_init hD (P := fun w => w 0 = x ∧ w i.castSucc = z)
            (Q := fun w => w 0 = x ∧ w i = z) (fun _ hv => hv)
        _ ≤ D^(j-1) * D := Nat.mul_le_mul_right D (ih i hi')
        _ = _ := by rw [← pow_succ]; congr 1; omega

/-- Each shorter path can be preceded by any neighbor of its start that it has not used. -/
private theorem lower_step {d : ℕ} (hd : ∀ x, d ≤ degree G x) (j : ℕ) :
    (d-(j+1)) * (paths G j).card ≤ (paths G (j+1)).card := by
  apply mul_card_image_le_card_of_maps_to (f := fun v : Word V (j+1) => Fin.tail v)
    (fun v hv => mem_paths_iff.mpr (path_tail (mem_paths_iff.mp hv)))
  intro w hw
  let N := G.neighborFinset (w 0)
  let used := univ.image w
  have hN : d ≤ N.card := (hd _).trans (card_neighbors G _).ge
  have hU : used.card ≤ j+1 := by
    simpa [used] using (card_image_le (s := univ) (f := w))
  calc
    d-(j+1) ≤ N.card - used.card := by omega
    _ ≤ (N \ used).card := le_card_sdiff _ _
    _ ≤ _ := by
      apply card_le_card_of_injOn (fun x => (Fin.cons x w : Word V (j+1)))
      · intro x hx
        obtain ⟨ha, hf⟩ := mem_sdiff.mp hx
        have hnew : x ∉ Set.range w := by
          rintro ⟨i, rfl⟩
          exact hf (mem_image_of_mem w (mem_univ i))
        have he := ((G.mem_neighborFinset _ _).mp ha).symm
        exact mem_filter.mpr ⟨mem_paths_iff.mpr (path_cons (mem_paths_iff.mp hw) he hnew),
          Fin.tail_cons ..⟩
      · intro x _ y _ h
        simpa using congrFun h 0

private theorem lower_count {d : ℕ} (hd : ∀ x, d ≤ degree G x) (t : ℕ) :
    Fintype.card V * (d-t)^t ≤ (paths G t).card := by
  induction t with
  | zero =>
    simp only [pow_zero, Nat.mul_one, ← card_univ]
    apply card_le_card_of_injOn (fun x _ => x)
    · intro x _
      exact mem_paths_iff.mpr ⟨fun i j _ => Fin.ext (by omega), Fin.elim0⟩
    · intro x _ y _ h
      exact congrFun h 0
  | succ t ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    have hp : (d-(t+1))^t ≤ (d-t)^t := Nat.pow_le_pow_left (by omega) _
    calc
      _ ≤ (Fintype.card V * (d-t)^t) * (d-(t+1)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)
      _ ≤ (paths G t).card * (d-(t+1)) := Nat.mul_le_mul_right _ ih
      _ ≤ _ := by rw [Nat.mul_comm]; exact lower_step hd t

/-- The four cardinal estimates for ordered simple paths. -/
theorem counts : Counts where
  start {_} _ _ {_} hD := start_count hD
  hit {_} _ _ {_} hD := hit_count hD
  extend {_} _ _ {_} hD := extend_count hD
  lower {_} _ _ {_} hd := lower_count hd

end Erdos571.Branch

export Erdos571.Branch (counts)
