import Submission.CapGraftLists
import Submission.CapGraftCollision

/-! Dense bounded pools: choose a uniform valid auxiliary for each designated tie,
with its full column fixed. Complete each local witness before testing collisions. -/
namespace Cap713.Sample
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {G : Graph n} {R : Fin n → Fin n → Prop} {τ : ℝ} {assist : Fin n → Finset (Fin n)}

private lemma Local.column_facts {p q : Fin n} (w : Local G p q) {i : LocalIdx} (h : i ≠ .inr 3) :
    (G.Adj p (w.label i) ∨ G.Adj q (w.label i)) ∧
    (w.label i ∈ pool G p q ∨ G.Adj (w.label (.inr 3)) (w.label i)) := by
  rcases i with u|j
  · exact ⟨Or.inl (w.pureP u), Or.inl (mem_pool_iff.mpr ⟨w.pureP u,w.pureQ u⟩)⟩
  · fin_cases j
    · exact ⟨Or.inl w.fullP, Or.inl (mem_pool_iff.mpr ⟨w.fullP,w.fullQ⟩)⟩
    · exact ⟨Or.inl w.leftP, Or.inr w.auxL⟩
    · exact ⟨Or.inr w.rightQ, Or.inr w.auxR⟩
    · exact (h rfl).elim

/-- Off-list fibers have size at most one for an auxiliary, and at most τ√n for
a side column. Pure and full columns are always in their own list. -/
lemma Screen.local_fiber_bound (cfg : Screen G R τ assist) (e : Tie) (l : Fin n) (A : Finset (Fin n))
    (w : A → Local G (cfg.pos (tieKey e).1.val) (cfg.pos (tieKey e).2.val))
    (hl : ∀ r, (w r).label (.inr 0) = l) (hr : ∀ r, (w r).label (.inr 3) = r.val)
    (i : LocalIdx) (z : Fin n) (ho : z ∉ cfg.privateList (.cross (.inr e))) :
    ((univ.filter fun r : A => (w r).label i = z).card : ℝ) ≤ max 1 (τ*Real.sqrt n) := by
  classical
  let U := univ.filter fun r : A => (w r).label i = z
  change (U.card : ℝ) ≤ _
  have atZ {r : A} (h : r ∈ U) : (w r).label i = z := (mem_filter.mp h).2
  by_cases ha : i = .inr 3
  · have hU : U.card ≤ ({z} : Finset (Fin n)).card := card_le_card_of_injOn Subtype.val
        (fun r h => mem_singleton.mpr ((hr r).symm.trans (ha ▸ atZ h))) Subtype.val_injective.injOn
    exact (show (U.card : ℝ) ≤ 1 by exact_mod_cast (show U.card ≤ 1 by simpa using hU)).trans (le_max_left ..)
  rcases U.eq_empty_or_nonempty with hu|⟨r₀,h₀⟩
  · rw [hu]; simp only [card_empty,Nat.cast_zero]; exact zero_le_one.trans (le_max_left ..)
  have hroot : z ∉ cfg.privateList .points := by
    rw [← atZ h₀]; rcases ((w r₀).column_facts ha).1 with h|h <;> exact cfg.not_point_of_adj h
  have hhot : z ∉ crossHot (G:=G) cfg.pos τ (.inr e) := fun h => ho (mem_sdiff.mpr ⟨h,hroot⟩)
  have hlp : l ∈ crossPool (G:=G) cfg.pos (.inr e) := hl r₀ ▸ mem_pool_iff.mpr ⟨(w r₀).fullP,(w r₀).fullQ⟩
  have hz : z ∉ hot G τ l := fun hz => hhot (mem_biUnion.mpr ⟨l,hlp,hz⟩)
  have hlz : l ≠ z := by rintro rfl; exact hz (mem_insert_self ..)
  have hcode : (code G l z : ℝ) < τ*Real.sqrt n := lt_of_not_ge
    (fun hh => hz (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,hh⟩)))
  have hU : U.card ≤ (pool G l z).card := by
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro r h
    have hf : G.Adj l r.val := by rw [← hl r, ← hr r]; exact (w r).auxF.symm
    apply mem_pool_iff.mpr; refine ⟨hf,?_⟩
    rcases ((w r).column_facts ha).2 with hp|hc
    · exact (ho (atZ h ▸ cfg.pool_private hp)).elim
    · rw [← atZ h, ← hr r]; exact hc.symm
  rw [code,if_neg hlz] at hcode
  exact (show (U.card : ℝ) ≤ (pool G l z).card by exact_mod_cast hU).trans (hcode.le.trans (le_max_right ..))

/-- Finite screened grafting theorem. There is no need for a bound on the size of a
hot list (or even an upper bound on a codegree) *after* the screen has been obtained. -/
theorem nonempty_copy_of_many_aux (cfg : Screen G R τ assist) (η : ℝ) (hη : 0 < η)
    (hτ : (graftSize : ℝ)^2 * τ < η) (hn : (graftSize : ℝ)^2 < η*Real.sqrt n)
    (hc : ∀ x y, R x y → t ≤ code G x y)
    (hm : ∀ x y, R x y → ∃ l, η*Real.sqrt n ≤ (validAux G x y l).card) : Nonempty (H.Copy G) := by
  classical
  let Q := Real.sqrt n
  have hsize : 0 ≤ (graftSize : ℝ)^2 := sq_nonneg _
  have hηQ : 0 < η*Q := hsize.trans_lt hn
  have hQ : 0 < Q := (mul_pos_iff_of_pos_left hη).mp hηQ
  let M := max 1 (τ*Q)
  let δ := M/(η*Q)
  have hM : (0:ℝ) ≤ M := zero_le_one.trans (le_max_left ..)
  have hδ : 0 ≤ δ := div_nonneg hM hηQ.le
  have hsmall : (Fintype.card Place : ℝ)^2 * δ < 1 := by
    rw [card_place]; change _ * (max 1 (τ*Q)/(η*Q)) < 1
    rw [← mul_div_assoc,div_lt_one hηQ, mul_max_of_nonneg _ _ hsize, max_lt_iff,mul_one,← mul_assoc]
    exact ⟨hn,mul_lt_mul_of_pos_right hτ hQ⟩
  choose l hl using fun e : Tie => hm _ _ (cfg.crossRel (.inr e))
  let A (e : Tie) := validAux G (cfg.pos (tieKey e).1.val) (cfg.pos (tieKey e).2.val) (l e)
  have hA (e) : η*Q ≤ (A e).card := hl e
  have hw (e) (r : A e) : ∃ w : Local G (cfg.pos (tieKey e).1.val) (cfg.pos (tieKey e).2.val),
      w.label (.inr 0) = l e ∧ w.label (.inr 3) = r.val := (mem_filter.mp r.property).2
  choose w wl wr using hw
  let D : Piece → Type
    | .cross (.inr e) => A e
    | _ => Unit
  let _inst (b : Piece) : Fintype (D b) := by rcases b with _|_|(z|e) <;> dsimp only [D] <;> infer_instance
  let _nonempty (b : Piece) : Nonempty (D b) := by
    rcases b with _|_|(z|e) <;> try exact ⟨()⟩
    exact Finset.nonempty_coe_sort.mpr (card_pos.mp (by exact_mod_cast (hηQ.trans_le (hA e))))
  let bch := cfg.bunches hc
  let lab : ∀ b : Piece, D b → (Slot b ↪ Fin n)
    | .points, _ => cfg.pos
    | .stars, _ => cfg.star
    | .cross (.inl z), _ => (bch z).trans (Function.Embedding.subtype _)
    | .cross (.inr e), r => (w e r).label
  have atom (b : Piece) (i : Slot b) (z : Fin n) (hz : z ∉ cfg.privateList b) :
      ((univ.filter fun x : D b => lab b x i = z).card : ℝ) ≤ δ * Fintype.card (D b) := by
    by_cases hall : ∀ r, lab b r i ∈ cfg.privateList b
    · have he : (univ.filter fun r : D b => lab b r i = z) = ∅ := by
        apply filter_false_of_mem; intro r _ h; exact hz (h ▸ hall r)
      rw [he,card_empty,Nat.cast_zero]; positivity
    rcases b with _|_|(y|e)
    · exact (hall (fun _ => cfg.point_private i)).elim
    · exact (hall (fun _ => cfg.star_private i)).elim
    · exact (hall (fun _ => cfg.pool_private (bch y i).property)).elim
    · have hB : (Fintype.card (D (.cross (.inr e))) : ℝ) = (A e).card := by simp [D]
      rw [hB]
      calc
        _ ≤ M := cfg.local_fiber_bound e (l e) (A e) (w e) (wl e) (wr e) i z hz
        _ = δ * (η*Q) := (div_mul_cancel₀ _ hηQ.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hA e) hδ
  obtain ⟨f,hf⟩ := choose_collision_free lab cfg.privateList cfg.private_sep δ hδ hsmall atom
  let W : TieLocals G cfg.pos := fun e => w e (f (.cross (.inr e)))
  refine ⟨copyOfGraft cfg.pos cfg.star cfg.star_adj bch W ?_⟩
  have he (i : Place) : graftMap cfg.pos cfg.star bch W i = lab i.1 (f i.1) i.2 := by
    obtain ⟨b,i⟩ := i; rcases b with _|_|(z|e) <;> rfl
  exact fun i j h => hf ((he i).symm.trans (h.trans (he j)))

/-- Actual ordinary copy, in the bounded-pool interface `t ≤ code ≤ K`. -/
def copyOfBoundedPool (cfg : Screen G R τ assist) (K : ℕ) (η : ℝ) (hη : 0 < η)
    (hτ : (graftSize : ℝ)^2 * τ < η) (hn : (graftSize : ℝ)^2 < η*Real.sqrt n)
    (hc : ∀ x y, R x y → t ≤ code G x y ∧ code G x y ≤ K)
    (hm : ∀ x y, R x y → ∃ l, η*Real.sqrt n ≤ (validAux G x y l).card) : H.Copy G :=
  Classical.choice (nonempty_copy_of_many_aux cfg η hη hτ hn (fun x y h => (hc x y h).1) hm)

end
end Cap713.Sample
