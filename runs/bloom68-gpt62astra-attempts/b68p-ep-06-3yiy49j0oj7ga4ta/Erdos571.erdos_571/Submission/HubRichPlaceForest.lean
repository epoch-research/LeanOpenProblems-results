import Submission.HubRichPlacePack

namespace Hub.RichPlace
open Finset Function SimpleGraph

variable {I E V : Type} [Fintype I] [Fintype E]
  {D : Diagram I E} {G : SimpleGraph V} {m j : ℕ}

/-- A uniform budget for the two stars, two rounds of block packing, and
one path under construction. -/
theorem room (D : Diagram I E) (m : ℕ) :
    2 + Fintype.card I + Fintype.card E * m + Fintype.card E * m + m ≤ reserve D m := by
  unfold reserve
  ring_nf
  omega

/-- Bank of a vertex at distance `n` from the `Z` end of a tail. -/
def bank (R : Reservoir G D m j) (n : ℕ) : Finset V :=
  if n % 2 = 0 then R.Z else R.U

private theorem bank_nonempty (R : Reservoir G D m j) (n : ℕ) : (bank R n).Nonempty := by
  unfold bank; split <;> first | exact R.Z_nonempty | exact R.U_nonempty

private theorem bank_away (R : Reservoir G D m j) (n : ℕ) {v : V} (hv : v ∈ bank R n) :
    v ≠ R.anchor ∧ ∀ i, v ≠ R.rows i := by
  classical
  apply R.away v
  unfold bank at hv
  split at hv
  · exact mem_union_right _ hv
  · exact mem_union_left _ hv

open scoped Classical in
private theorem bank_degree (R : Reservoir G D m j) (n : ℕ) (v : V) (hv : v ∈ bank R (n+1)) :
    reserve D m ≤ ((bank R n).filter (G.Adj v)).card := by
  by_cases hn : n % 2 = 0
  · have hn' : (n+1) % 2 ≠ 0 := by omega
    simp only [bank, hn', if_neg, not_false_eq_true] at hv
    simpa [bank, hn] using R.minU v hv
  · have hn' : (n+1) % 2 = 0 := by omega
    simp only [bank, hn', if_true] at hv
    simpa [bank, hn] using R.minZ v hv

/-- Put the right branches at distinct neighbors of a single hub in the
opposite bank. The left spoke images are the given anchor and rows. -/
theorem stars (R : Reservoir G D m j) (h : ℕ) :
    ∃ (hub : Bool → V) (branch : I → V), Injective (Sum.elim hub branch) ∧
      (∀ i, G.Adj (hub (D.side i)) (branch i)) ∧
      (∀ i (hs : D.side i = false), branch i = R.rows ⟨i,hs⟩) ∧
      ∀ i, D.side i = true → branch i ∈ bank R h := by
  classical
  obtain ⟨w, hw⟩ := bank_nonempty R (h+1)
  let Y := {i : I // D.side i = true}
  have hY : Fintype.card Y ≤ Fintype.card I := Fintype.card_subtype_le _
  have hI : Fintype.card I ≤ reserve D m := by have := room D m; omega
  obtain ⟨y, hyr⟩ := Function.Embedding.exists_of_card_le_finset
    (hY.trans (hI.trans (bank_degree R h w hw)))
  have hy (i : Y) : y i ∈ bank R h ∧ G.Adj w (y i) :=
    mem_filter.mp (hyr (Set.mem_range_self i))
  have wa := bank_away R _ hw
  have ya (i : Y) := bank_away R _ (hy i).1
  let hub : Bool → V := fun b => if b then w else R.anchor
  let branch (i : I) : V := if hs : D.side i = false then R.rows ⟨i,hs⟩
    else y ⟨i, Bool.eq_true_of_not_eq_false hs⟩
  have bL (i : I) (hs : D.side i = false) : branch i = R.rows ⟨i,hs⟩ := dif_pos hs
  have bR (i : I) (hs : D.side i = true) : branch i = y ⟨i,hs⟩ :=
    dif_neg (by simp [hs])
  have hh : Injective hub := by
    intro a b he
    cases a <;> cases b
    · rfl
    · exact (wa.1 he.symm).elim
    · exact (wa.1 he).elim
    · rfl
  have hb : Injective branch := by
    intro a b he
    cases ha : D.side a <;> cases hc : D.side b
    · rw [bL a ha, bL b hc] at he
      exact congrArg Subtype.val (R.rows.injective he)
    · rw [bL a ha, bR b hc] at he
      exact ((ya _).2 _ he.symm).elim
    · rw [bR a ha, bL b hc] at he
      exact ((ya _).2 _ he).elim
    · rw [bR a ha, bR b hc] at he
      exact congrArg Subtype.val (y.injective he)
  refine ⟨hub, branch, hh.sumElim hb ?_, ?_, bL, ?_⟩
  · intro b i
    cases b <;> cases hs : D.side i
    · rw [bL i hs]; exact (R.spokes _).ne
    · rw [bR i hs]; exact (ya _).1.symm
    · rw [bL i hs]; exact wa.2 _
    · rw [bR i hs]; exact (hy _).2.ne
  · intro i
    cases hs : D.side i
    · rw [bL i hs]; exact R.spokes _
    · rw [bR i hs]; exact (hy _).2
  · intro i hs; rw [bR i hs]; exact (hy _).1

/-- Grow a private tail from `y`, storing it in route order (from `Z` to
`y`). The protected entries are precisely the indices strictly before the
last, also when the tail has length zero. -/
theorem tail (R : Reservoir G D m j) (n : ℕ) (y : V) (hy : y ∈ bank R n)
    (B : Finset V) (hB : B.card + n ≤ reserve D m) :
    ∃ t : Seq V n, t 0 ∈ R.Z ∧ t (Fin.last n) = y ∧ IsWalk G t ∧
      Injective t ∧ ∀ i : Fin n, t i.castSucc ∉ B := by
  classical
  induction n generalizing y B with
  | zero =>
    refine ⟨fun _ => y, by simpa [bank] using hy, rfl, fun i => i.elim0, ?_, fun i => i.elim0⟩
    intro a b _; exact Fin.ext (by omega)
  | succ n ih =>
    obtain ⟨y', hnbr, hfresh⟩ := exists_mem_notMem_of_card_lt_card
      (lt_of_lt_of_le (show B.card < reserve D m by omega) (bank_degree R n y hy))
    obtain ⟨hy', hadj⟩ := mem_filter.mp hnbr
    have hsize := card_insert_le y B
    obtain ⟨t, hz, hend, hwalk, hi, hav⟩ := ih y' hy' (insert y B) (by omega)
    have ny (i : Fin (n+1)) : t i ≠ y := by
      cases i using Fin.lastCases with
      | last => rw [hend]; exact hadj.ne.symm
      | cast k => intro he; exact hav k (he ▸ mem_insert_self ..)
    refine ⟨Fin.snoc t y, by simpa using hz, Fin.snoc_last .., ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa [hend] using hadj.symm
      | cast k => simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hwalk k
    · apply Fin.snoc_injective_of_injective hi
      rintro ⟨i, he⟩; exact ny i he
    · intro i
      rw [Fin.snoc_castSucc]
      cases i using Fin.lastCases with
      | last => rwa [hend]
      | cast k => exact fun he => hav k (mem_insert_of_mem he)

/-- The part placed before invoking richness: all the spokes and the last
`h` steps of every route. Only the final branch is omitted from each tail's
private block, so this works without modification when `h = 0`. -/
structure Forest (R : Reservoir G D m j) (h : ℕ) where
  base : Bool ⊕ I → V
  tail : E → Seq V h
  inj : Injective (Sum.elim base (fun q : E × Fin h => tail q.1 q.2.castSucc))
  spoke : ∀ i, G.Adj (base (.inl (D.side i))) (base (.inr i))
  left_eq : ∀ e, base (.inr (D.left e)) = R.rows ⟨_, D.left_side e⟩
  inZ : ∀ e, tail e 0 ∈ R.Z
  end_eq : ∀ e, tail e (Fin.last h) = base (.inr (D.right e))
  walk : ∀ e, IsWalk G (tail e)

/-- Grow all the tails before reserving any rich-link interiors. -/
theorem forest (R : Reservoir G D m j) (h : ℕ) (hh : h ≤ m) : Nonempty (Forest R h) := by
  classical
  let _ : Inhabited V := ⟨R.anchor⟩
  obtain ⟨hub, branch, hbase, hspoke, hleft, hright⟩ := stars R h
  let base := Sum.elim hub branch
  let B := univ.image base
  have hB : B.card ≤ 2 + Fintype.card I := calc
    _ ≤ (univ : Finset (Bool ⊕ I)).card := card_image_le
    _ = _ := by simp
  let P (e : E) (t : Seq V h) := t 0 ∈ R.Z ∧ t (Fin.last h) = branch (D.right e) ∧ IsWalk G t
  have step (e : E) (S : Finset V) (hS : S.card ≤ B.card + Fintype.card E * Fintype.card (Fin h)) :
      ∃ t : Seq V h, P e t ∧ Injective (fun i : Fin h => t i.castSucc) ∧ ∀ i : Fin h, t i.castSucc ∉ S := by
    simp only [Fintype.card_fin] at hS
    have hmul := Nat.mul_le_mul_left (Fintype.card E) hh
    have hr := room D m
    obtain ⟨t, hz, he, hw, hi, hf⟩ := tail R h _ (hright _ (D.right_side e)) S (by omega)
    exact ⟨t, ⟨hz, he, hw⟩, hi.comp (Fin.castSucc_injective h), hf⟩
  obtain ⟨t, ht, hti, htf⟩ := pack (fun (t : Seq V h) (i : Fin h) => t i.castSucc) P B step
  exact ⟨{ base := base, tail := t,
           inj := hbase.sumElim hti (fun a q he => htf q (he ▸ mem_image_of_mem base (mem_univ a))),
           spoke := hspoke, left_eq := fun e => hleft _ (D.left_side e),
           inZ := fun e => (ht e).1, end_eq := fun e => (ht e).2.1, walk := fun e => (ht e).2.2 }⟩

end Hub.RichPlace
