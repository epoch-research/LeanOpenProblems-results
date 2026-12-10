import Submission.PathAPI

/-! # Counting simple path frames in graphs of bounded degree -/

namespace E571

variable {V : Type*}

/-- Restricting a simple path to a consecutive segment preserves simplicity. -/
theorem IsSP.seg {G : SimpleGraph V} {j : ℕ} {p : PFrame V j} (hp : IsSP G p)
    (a l : ℕ) (h : a + l ≤ j) : IsSP G (seg a l h p) := by
  constructor
  · intro i k hik
    apply Fin.ext
    have he := congrArg Fin.val (hp.1 hik)
    change a + i.val = a + k.val at he
    omega
  · intro i
    exact hp.2 ⟨a + i.val, by omega⟩

private theorem sp_rev {G : SimpleGraph V} {k : ℕ} {p : PFrame V k} (hp : IsSP G p) :
    IsSP G (fun i : Fin (k + 1) => p i.rev) := by
  refine ⟨hp.1.comp Fin.rev_injective, ?_⟩
  intro i
  simpa only [Fin.rev_castSucc, Fin.rev_succ] using (hp.2 i.rev).symm

private theorem eq_at_of_seg_eq {j a l : ℕ} {h : a + l ≤ j} {p r : PFrame V j}
    (he : seg a l h p = seg a l h r) (i : Fin (j + 1)) (h₁ : a ≤ i.val)
    (h₂ : i.val ≤ a + l) : p i = r i := by
  let u : Fin (l + 1) := ⟨i.val - a, by omega⟩
  have hi : (⟨a + u.val, by omega⟩ : Fin (j + 1)) = i := Fin.ext (by dsimp [u]; omega)
  simpa only [seg, hi] using congrFun he u

section Counts

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (hd : ∀ v, G.degree v ≤ D)

include hd

open Classical in
/-- At most `D ^ j` simple paths of length `j` start at a prescribed vertex. -/
theorem card_sp_start_le (x : V) (j : ℕ) :
    ((Finset.univ : Finset (PFrame V j)).filter (fun p => IsSP G p ∧ p 0 = x)).card ≤ D ^ j := by
  classical
  induction j with
  | zero =>
    rw [pow_zero, Finset.card_le_one]
    intro p hp r hr
    funext i
    rw [Fin.eq_zero i]
    exact (Finset.mem_filter.mp hp).2.2.trans (Finset.mem_filter.mp hr).2.2.symm
  | succ j ih =>
    let A := (Finset.univ : Finset (PFrame V j)).filter (fun p => IsSP G p ∧ p 0 = x)
    let N (r : PFrame V j) := G.neighborFinset (r (Fin.last j))
    let init (p : PFrame V (j + 1)) : PFrame V j := fun i => p i.castSucc
    let code (p : PFrame V (j + 1)) : (r : PFrame V j) × V := ⟨init p, p (Fin.last (j + 1))⟩
    calc
      _ ≤ (A.sigma N).card := by
        apply Finset.card_le_card_of_injOn code
        · intro p hp
          obtain ⟨hsp, hx⟩ := (Finset.mem_filter.mp hp).2
          apply Finset.mem_sigma.mpr
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
          · have hi : seg 0 j (by omega) p = init p := by
              funext i
              simp [seg, init]
              rfl
            change IsSP G (init p)
            exact hi ▸ (hsp.seg 0 j (by omega))
          · simpa [code, init] using hx
          · exact (G.mem_neighborFinset _ _).mpr (hsp.2 (Fin.last j))
        · intro p _ r _ he
          funext i
          exact Fin.lastCases (congrArg (fun s => s.2) he)
            (fun t => congrFun (congrArg Sigma.fst he) t) i
      _ = ∑ r ∈ A, (N r).card := Finset.card_sigma A N
      _ ≤ ∑ _r ∈ A, D := Finset.sum_le_sum (fun r _ => hd (r (Fin.last j)))
      _ = A.card * D := by simp
      _ ≤ D ^ (j + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih

open Classical in
/-- Fixing a segment of length `l` leaves at most `D ^ (j - l)` possible whole paths. -/
theorem card_sp_seg_le (j a l : ℕ) (h : a + l ≤ j) (q : PFrame V l) :
    ((Finset.univ : Finset (PFrame V j)).filter
      (fun p => IsSP G p ∧ seg a l h p = q)).card ≤ D ^ (j - l) := by
  classical
  let b := j - (a + l)
  have ha : 0 + a ≤ j := by omega
  have hb : (a + l) + b ≤ j := by dsimp [b]; omega
  let L (p : PFrame V j) : PFrame V a := fun i => seg 0 a ha p i.rev
  let R (p : PFrame V j) := seg (a + l) b hb p
  let A := (Finset.univ : Finset (PFrame V a)).filter (fun r => IsSP G r ∧ r 0 = q 0)
  let B := (Finset.univ : Finset (PFrame V b)).filter (fun r => IsSP G r ∧ r 0 = q (Fin.last l))
  calc
    _ ≤ (A ×ˢ B).card := by
      apply Finset.card_le_card_of_injOn (fun p => (L p, R p))
      · intro p hp
        obtain ⟨hsp, hq⟩ := (Finset.mem_filter.mp hp).2
        apply Finset.mem_product.mpr
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, sp_rev (hsp.seg 0 a ha), ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp.seg (a + l) b hb, ?_⟩⟩
        · simpa [L, seg] using congrFun hq 0
        · simpa [R, seg] using congrFun hq (Fin.last l)
      · intro p hp r hr he
        have hl : seg 0 a ha p = seg 0 a ha r := by
          funext i
          simpa [L] using congrFun (congrArg Prod.fst he) i.rev
        have hm := (Finset.mem_filter.mp hp).2.2.trans (Finset.mem_filter.mp hr).2.2.symm
        have ht : seg (a + l) b hb p = seg (a + l) b hb r := congrArg Prod.snd he
        funext i
        by_cases h₁ : i.val ≤ a
        · exact eq_at_of_seg_eq hl i (by omega) (by omega)
        by_cases h₂ : i.val ≤ a + l
        · exact eq_at_of_seg_eq hm i (by omega) h₂
        · exact eq_at_of_seg_eq ht i (by omega) (by dsimp [b]; omega)
    _ = A.card * B.card := Finset.card_product A B
    _ ≤ D ^ a * D ^ b := Nat.mul_le_mul (card_sp_start_le G D hd (q 0) a)
      (card_sp_start_le G D hd (q (Fin.last l)) b)
    _ = D ^ (j - l) := by rw [← pow_add]; congr 1; dsimp [b]; omega

open Classical in
/-- With only the second vertex prescribed, the endpoints are already determined by
length-`j` paths starting there. -/
theorem card_sp_endpoints_second_le (w : V) (j : ℕ) :
    (((Finset.univ : Finset (PFrame V (j + 1))).filter
      (fun p => IsSP G p ∧ p 1 = w)).image (fun p => p (Fin.last (j + 1)))).card ≤ D ^ j := by
  classical
  let B := (Finset.univ : Finset (PFrame V j)).filter (fun r => IsSP G r ∧ r 0 = w)
  have h : 1 + j ≤ j + 1 := by omega
  calc
    _ ≤ (B.image (fun r => r (Fin.last j))).card := by
      apply Finset.card_le_card
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hsp, hw⟩ := (Finset.mem_filter.mp hp).2
      apply Finset.mem_image.mpr
      refine ⟨seg 1 j h p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp.seg 1 j h, ?_⟩, ?_⟩
      · calc
          seg 1 j h p 0 = p 1 := congrArg p (Fin.ext (by simp))
          _ = w := hw
      · exact congrArg p (Fin.ext (by simp [Nat.add_comm]))
    _ ≤ B.card := Finset.card_image_le
    _ ≤ D ^ j := card_sp_start_le G D hd w j

end Counts

end E571
