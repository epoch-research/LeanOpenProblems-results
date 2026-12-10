import Submission.LiftDefs

namespace Erdos571.Lift.Row
open SimpleGraph Finset

variable {V : Type} {j : ℕ} {G : SimpleGraph V}

@[simp] theorem mem_paths [Fintype V] {p : Row V j} : p ∈ paths G j ↔ isPath G p := by
  simp [paths]

/-- Restriction to a contiguous interval preserves the path property. -/
theorem sub_path {f : Row V j} (hp : isPath G f) (a t : ℕ) (ha : a+t ≤ j) :
    isPath G (f.sub a t ha) := by
  constructor
  · intro i
    exact hp.1 ⟨a+i.val, by omega⟩
  · intro i i' h
    have h' := congrArg Fin.val (hp.2 h)
    apply Fin.ext
    change a+i.val = a+i'.val at h'
    omega

@[simp] theorem sub_all (f : Row V j) (h : 0+j ≤ j) : f.sub 0 j h = f := by
  funext i
  simp [sub]

@[simp] theorem sub_sub (f : Row V j) (a t : ℕ) (h : a+t ≤ j)
    (b s : ℕ) (h' : b+s ≤ t) :
    (f.sub a t h).sub b s h' = f.sub (a+b) s (by omega) := by
  funext i
  simp [sub, Nat.add_assoc]

/-- The two segments meeting at the split position determine the entire row. -/
theorem eq_of_sub_eq {f g : Row V j} (s : ℕ) (hs : s ≤ j)
    (h₁ : f.sub 0 s (by omega) = g.sub 0 s (by omega))
    (h₂ : f.sub s (j-s) (by omega) = g.sub s (j-s) (by omega)) : f = g := by
  funext i
  by_cases hi : i.val ≤ s
  · simpa [sub] using congrFun h₁ (⟨i.val, by omega⟩ : Fin (s+1))
  · have h := congrFun h₂ (⟨i.val-s, by omega⟩ : Fin (j-s+1))
    simpa [sub, Nat.add_sub_of_le (show s ≤ i.val by omega)] using h

private theorem cons_path {p : Row V j} (hp : isPath G p) {x : V}
    (hx : G.Adj x p.first) (hn : x ∉ p.verts) : isPath G (Fin.cons x p : Row V (j+1)) := by
  classical
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => simpa [first] using hx
    | succ i => simpa only [Fin.castSucc_succ, Fin.cons_succ] using hp.1 i
  · apply Fin.cons_injective_of_injective _ hp.2
    rintro ⟨i, rfl⟩
    exact hn (mem_image_of_mem _ (mem_univ i))

theorem card_paths_zero [Fintype V] (G : SimpleGraph V) : (paths G 0).card = Fintype.card V := by
  have h : paths G 0 = univ := by
    ext p
    simp only [mem_paths, mem_univ, iff_true]
    exact ⟨fun i => i.elim0, fun _ _ _ => Fin.ext (by omega)⟩
  rw [h, card_univ, Fintype.card_pi_const]
  simp

private theorem lower_step [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (j D : ℕ) (hmin : ∀ v, D ≤ G.degree v) :
    (paths G j).card * (D-(j+1)) ≤ (paths G (j+1)).card := by
  classical
  let N (p : Row V j) := G.neighborFinset p.first \ p.verts
  have hN (p : Row V j) : D-(j+1) ≤ (N p).card := by
    have hv : p.verts.card ≤ j+1 := by
      simpa [verts] using (Finset.card_image_le (s := univ) (f := p))
    refine le_trans ?_ (le_card_sdiff p.verts (G.neighborFinset p.first))
    rw [G.card_neighborFinset_eq_degree]
    have := hmin p.first
    omega
  calc
    _ = ∑ _p ∈ paths G j, (D-(j+1)) := by simp
    _ ≤ ∑ p ∈ paths G j, (N p).card := sum_le_sum fun p _ => hN p
    _ = ((paths G j).sigma N).card := (card_sigma ..).symm
    _ ≤ _ := by
      apply card_le_card_of_injOn (fun z : (Σ _ : Row V j, V) => (Fin.cons z.2 z.1 : Row V (j+1)))
      · rintro ⟨p, x⟩ h
        obtain ⟨hp, hx⟩ := mem_sigma.mp h
        obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
        exact mem_paths.mpr (cons_path (mem_paths.mp hp) ((G.mem_neighborFinset _ _).mp hx).symm hn)
      · rintro ⟨p, x⟩ _ ⟨q, y⟩ _ h
        obtain ⟨rfl, rfl⟩ := Fin.cons_inj.mp h
        rfl

/-- Starting with any vertex, choose a fresh neighbor once per step. -/
theorem paths_lower [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (j D : ℕ) (hmin : ∀ v, D ≤ G.degree v) :
    Fintype.card V * (D-j)^j ≤ (paths G j).card := by
  induction j with
  | zero => simp [card_paths_zero]
  | succ j ih =>
    have h : (D-(j+1))^j ≤ (D-j)^j := Nat.pow_le_pow_left (by omega) _
    rw [pow_succ, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ h).trans ih)).trans (lower_step G j D hmin)

/-- Bound the fibers of a one-vertex deletion by mapping the omitted vertex to a neighbor. -/
private theorem count_trim [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ : ℕ) (hmax : ∀ v, G.degree v ≤ δ) {P : Finset (Row V (j+1))} {T : Finset (Row V j)}
    (trim : Row V (j+1) → Row V j) (endpoint : Row V j → V) (lost : Row V (j+1) → V)
    (hT : ∀ p ∈ P, trim p ∈ T) (he : ∀ p ∈ P, G.Adj (endpoint (trim p)) (lost p))
    (hinj : ∀ p q, trim p = trim q → lost p = lost q → p = q) : P.card ≤ T.card * δ := by
  classical
  rw [Nat.mul_comm]
  apply card_le_mul_card_image_of_maps_to hT
  intro q _
  calc
    _ ≤ (G.neighborFinset (endpoint q)).card := by
      apply card_le_card_of_injOn lost
      · intro p hp
        obtain ⟨hP, hq⟩ := mem_filter.mp hp
        rw [← hq]
        exact (G.mem_neighborFinset _ _).mpr (he p hP)
      · intro p hp p' hp' hx
        exact hinj p p' ((mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm) hx
    _ ≤ δ := hmax _

private theorem trim_right_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ : ℕ) (hmax : ∀ v, G.degree v ≤ δ) {P : Finset (Row V (j+1))} {T : Finset (Row V j)}
    (hP : ∀ p ∈ P, isPath G p) (hT : ∀ p ∈ P, p.sub 0 j (by omega) ∈ T) :
    P.card ≤ T.card * δ := by
  apply count_trim G δ hmax (fun p => p.sub 0 j (by omega)) last last hT
  · intro p hp
    simp only [last, sub, Fin.val_last, Nat.zero_add]
    exact (hP p hp).1 (Fin.last j)
  · intro p q h hl
    funext i
    cases i using Fin.lastCases with
    | last => exact hl
    | cast i =>
      have hi := congrFun h i
      simp only [sub, Nat.zero_add] at hi
      exact hi

private theorem trim_left_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ : ℕ) (hmax : ∀ v, G.degree v ≤ δ) {P : Finset (Row V (j+1))} {T : Finset (Row V j)}
    (hP : ∀ p ∈ P, isPath G p) (hT : ∀ p ∈ P, p.sub 1 j (by omega) ∈ T) :
    P.card ≤ T.card * δ := by
  apply count_trim G δ hmax (fun p => p.sub 1 j (by omega)) first first hT
  · intro p hp
    exact ((hP p hp).1 0).symm
  · intro p q h h₀
    funext i
    cases i using Fin.cases with
    | zero => exact h₀
    | succ i =>
      have hi := congrFun h i
      simp only [sub, Nat.one_add] at hi
      exact hi

open Classical in
/-- Extend a specified contiguous subrow by free steps on either side. -/
theorem extend_sub_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ n t a : ℕ) (hmax : ∀ v, G.degree v ≤ δ) (ha : a+t ≤ n) (S : Finset (Row V t)) :
    ((paths G n).filter (fun p => p.sub a t ha ∈ S)).card ≤ S.card * δ^(n-t) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ n by omega)
  rw [Nat.add_sub_cancel_left]
  induction d generalizing a with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp only [Nat.add_zero, pow_zero, Nat.mul_one]
    exact card_le_card fun p hp => by simpa using (mem_filter.mp hp).2
  | succ d ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    cases a with
    | zero =>
      apply le_trans _ (Nat.mul_le_mul_right δ (ih 0 (by omega)))
      apply trim_right_le G δ hmax (fun p hp => mem_paths.mp (mem_filter.mp hp).1)
      intro p hp
      obtain ⟨hp, hS⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_paths.mpr (sub_path (mem_paths.mp hp) ..), by simpa using hS⟩
    | succ a =>
      apply le_trans _ (Nat.mul_le_mul_right δ (ih a (by omega)))
      apply trim_left_le G δ hmax (fun p hp => mem_paths.mp (mem_filter.mp hp).1)
      intro p hp
      obtain ⟨hp, hS⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_paths.mpr (sub_path (mem_paths.mp hp) ..), by
        have he : (p.sub 1 (t+d) (show 1+(t+d) ≤ (t+d)+1 by omega)).sub a t (by omega) = p.sub (a+1) t ha := by
          funext i
          apply congrArg p
          apply Fin.ext
          change 1+(a+i.val) = (a+1)+i.val
          omega
        exact (congrArg (· ∈ S) he).mpr hS⟩

open Classical in
/-- Upper bound on ordered paths starting at a fixed vertex. -/
theorem first_bound [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ j : ℕ) (hmax : ∀ v, G.degree v ≤ δ) (u : V) :
    ((paths G j).filter (fun p => p.first = u)).card ≤ δ^j := by
  let S : Finset (Row V 0) := {fun _ => u}
  have h := extend_sub_le G δ j 0 0 hmax (by omega) S
  calc
    _ ≤ ((paths G j).filter (fun p => p.sub 0 0 (by omega) ∈ S)).card := by
      apply card_le_card
      intro p hp
      obtain ⟨hp, h₀⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨hp, mem_singleton.mpr ?_⟩
      funext i
      obtain rfl : i = 0 := Fin.ext (by omega)
      exact h₀
    _ ≤ _ := by simpa [S] using h

end Erdos571.Lift.Row
