import Submission.UpGridPaths

/-! A large family of paths from a spare endpoint provides a disjoint two-level terminal fan. -/
namespace E571.Up
noncomputable section
open Finset SimpleGraph Function
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Count original rich paths and discard the one possible collision with the left star. -/
theorem clean_paths {j D M H : ℕ} (hj : 2 ≤ j) (hD : 0 < D) (hdeg : ∀ v, G.degree v ≤ D)
    (s : Finset (Word V j)) (c : V → ℕ) (hw : ∀ p ∈ s, Arc G p) (hl : Layer c s)
    (X Y : Finset V) (v x : V) (hcv : c v = 1) (hcX : ∀ z ∈ X, c z = 0)
    (hxy : ∀ y ∈ Y, M ≤ (fib s ends (x,y)).card) (hM : (H+2)*D^(j-1) ≤ M*Y.card) :
    ∃ E : Finset (Word V j), H*D^(j-1) < E.card ∧ (∀ p ∈ E, Arc G p) ∧
      (∀ p ∈ E, val p 0 = x ∧ val p j ∈ Y) ∧
      ∀ p ∈ E, ∀ i ≤ j, val p i ∉ insert v (X.erase x) := by
  let t := s.filter (fun p => val p 0 = x ∧ val p j ∈ Y)
  have ht : t ⊆ s := filter_subset ..
  have hcard : M*Y.card ≤ t.card := by
    rw [mul_comm]; apply fibers_ge (f := fun p => val p j); intro y hy
    refine (hxy y hy).trans (card_le_card ?_); intro p hp; obtain ⟨hps,he⟩ := mem_fib.mp hp
    have hy' : val p j = y := congrArg Prod.snd he
    exact mem_fib.mpr ⟨mem_filter.mpr ⟨hps,congrArg Prod.fst he,hy' ▸ hy⟩,hy'⟩
  let bad := fib t (fun p => val p 1) v
  have hb : bad.card ≤ D^(j-1) := by
    apply factor_count hdeg _ (fun p hp => hw _ (ht (mem_fib.mp hp).1)) 0 1 (by omega) (fun i => if i=0 then x else v)
    intro p hp; obtain ⟨hpt,hv⟩ := mem_fib.mp hp; have hx := (mem_filter.mp hpt).2.1
    funext i; fin_cases i <;> simpa [seg] using ‹_›
  let E := t \ bad
  have hsum : E.card+bad.card=t.card := card_sdiff_add_card_eq_card (fun _ hp => (mem_fib.mp hp).1)
  have hpos := pow_pos hD (j-1); have hh := hM.trans hcard; rw [add_mul] at hh
  refine ⟨E,by omega,fun p hp => hw _ (ht (mem_sdiff.mp hp).1),fun p hp => (mem_filter.mp (mem_sdiff.mp hp).1).2,?_⟩
  intro p hp i hi him; have hpt := (mem_sdiff.mp hp).1; have hps := ht hpt
  have hc := hl p hps i hi
  rcases mem_insert.mp him with hv|hx
  · rw [hv,hcv] at hc; subst i; exact (mem_sdiff.mp hp).2 (mem_fib.mpr ⟨hpt,hv⟩)
  · obtain ⟨hn,hX⟩ := mem_erase.mp hx; rw [hcX _ hX] at hc; subst i; exact hn (mem_filter.mp hpt).2.1

/-- The two last free coordinates provide branches `W` adjacent to one center; every
branch has many clean neighbors in the grid's right-hand set. -/
theorem terminal_fan {j D r n : ℕ} (hj : 2 ≤ j) (hD : ∀ v, G.degree v ≤ D)
    (s : Finset (Word V j)) (x : V) (Y L : Finset V) (hw : ∀ p ∈ s, Arc G p)
    (hs : ∀ p ∈ s, val p 0 = x ∧ val p j ∈ Y) (havoid : ∀ p ∈ s, ∀ i ≤ j, val p i ∉ L)
    (hcard : (r+n)*D^(j-1) < s.card) : ∃ (b : V) (W : Finset V), b ∉ L ∧ n < W.card ∧
      ∀ w ∈ W, G.Adj b w ∧ w ∉ L ∧ r < (Y.filter (fun y => G.Adj w y ∧ y ∉ L)).card := by
  let F := s.image (seg 0 (j-2))
  have hpos : s.Nonempty := card_pos.mp (by omega)
  have hF : F.card ≤ D^(j-2) := start_count hD F (fun q hq => by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq; exact (hw _ hp).seg (by omega)) x
    (fun q hq => by obtain ⟨p,hp,rfl⟩ := mem_image.mp hq; simpa using (hs _ hp).1)
  obtain ⟨q,_,hbig⟩ := largest_fiber (s := s) (t := F) (f := seg 0 (j-2)) (fun _ hp => mem_image_of_mem _ hp) (hpos.image _)
  let t := fib s (seg 0 (j-2)) q
  have hsize : (r+n)*D < t.card := by
    apply Nat.lt_of_mul_lt_mul_left (a := D^(j-2))
    calc D^(j-2)*((r+n)*D) = (r+n)*D^(j-1) := by rw [show j-1=(j-2)+1 by omega,pow_succ]; ring
         _ < _ := hcard
         _ ≤ _ := hbig.trans (Nat.mul_le_mul_right _ hF)
  have ht : t ⊆ s := fun _ hp => (mem_fib.mp hp).1
  let b := val q (j-2)
  let lab (p : Word V j) := val p (j-1)
  let U := t.image lab
  have hu p (hp : p ∈ t) : val p (j-2) = b := by simpa [b] using congrArg (fun q => val q (j-2)) (mem_fib.mp hp).2
  obtain ⟨p₀,hp₀⟩ := card_pos.mp (show 0 < t.card by omega)
  have hb : b ∉ L := hu p₀ hp₀ ▸ havoid _ (ht hp₀) _ (by omega)
  have hU w (hw' : w ∈ U) : G.Adj b w ∧ w ∉ L := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw'
    exact ⟨by simpa [hu _ hp,lab,show j-2+1=j-1 by omega] using hw _ (ht hp) (j-2) (by omega),havoid _ (ht hp) _ (by omega)⟩
  have hUc : U.card ≤ D := (card_le_card (t := G.neighborFinset b) (fun _ hw => (G.mem_neighborFinset ..).mpr (hU _ hw).1)).trans (hD _)
  let tips (w : V) := Y.filter (fun y => G.Adj w y ∧ y ∉ L)
  have htD w : (tips w).card ≤ D := (card_le_card (t := G.neighborFinset w) (fun y hy => (G.mem_neighborFinset ..).mpr (mem_filter.mp hy).2.1)).trans (hD _)
  have hpin w : (fib t lab w).card ≤ (tips w).card := by
    apply card_le_card_of_injOn (fun p => val p j)
    · intro p hp; obtain ⟨hpt,he⟩ := mem_fib.mp hp; change val p (j-1) = w at he
      exact mem_filter.mpr ⟨(hs p (ht hpt)).2,by simpa [he,show j-1+1=j by omega] using hw p (ht hpt) (j-1) (by omega),havoid _ (ht hpt) _ le_rfl⟩
    · intro p hp p' hp' he
      have hp1 := (mem_fib.mp hp).1; have hp2 := (mem_fib.mp hp').1
      have hq := (mem_fib.mp hp1).2.trans (mem_fib.mp hp2).2.symm
      apply word_ext; intro i hi; by_cases hi' : i ≤ j-2
      · simpa [hi'] using congrArg (fun q => val q i) hq
      · by_cases h : i = j
        · simpa [h] using he
        · have h : i = j-1 := by omega
          rw [h]; exact (mem_fib.mp hp).2.trans (mem_fib.mp hp').2.symm
  let W := U.filter (fun w => r < (tips w).card)
  let B := U.filter (fun w => ¬r < (tips w).card)
  have hW : n < W.card := by
    by_contra! hh
    have hi : ∑ w ∈ W,(fib t lab w).card ≤ n*D := (sum_le_card_nsmul W _ D (fun w _ => (hpin w).trans (htD w))).trans (Nat.mul_le_mul_right _ hh)
    have low : ∑ w ∈ B,(fib t lab w).card ≤ D*r := (sum_le_card_nsmul B _ r (fun w hw => (hpin w).trans (le_of_not_gt (mem_filter.mp hw).2))).trans (Nat.mul_le_mul_right _ ((card_filter_le ..).trans hUc))
    have hcnt : (∑ w ∈ W,(fib t lab w).card) + (∑ w ∈ B,(fib t lab w).card) = t.card := calc
      _ = ∑ w ∈ U,(fib t lab w).card := sum_filter_add_sum_filter_not ..
      _ = _ := (card_eq_sum_card_fiberwise (f := lab) (t := U) (by intro _ hp; exact mem_image_of_mem _ hp)).symm
    exact hsize.not_ge (hcnt ▸ (add_le_add hi low).trans_eq (by ring))
  exact ⟨b,W,hb,hW,fun w hw => ⟨(hU _ (mem_filter.mp hw).1).1,(hU _ (mem_filter.mp hw).1).2,(mem_filter.mp hw).2⟩⟩
end
end E571.Up
