import Submission.Proof.PacketStrataBudget

/-! # Anchored extraction of a single planar carrier
Start with a continuum test that the target pin has rank at most one over
the parameters and ONE opposite tuple. Its polynomial prediction may vary
with that tuple. A single actual anchor specializes a single bounded-degree
nonzero wall, supporting a squared-density sublist of the original rows. -/
namespace PacketStrata.Physical
noncomputable section
open Finset Audit104 MesoPack
open scoped Classical
variable {k : ℕ} {b : Type} [Fintype b]

/-- Countability compactness supplies BOTH the multiplicity price and the
degree bound before any numerical coefficients, anchors, or edges are given. -/
theorem anchored_wall (s t : Role) (ne : s ≠ t) (j : Fin k) (H : (b ⊕ Slot k → ℝ) → Prop) (reg : Regular H)
    (rank : ∀ p w, H (Sum.elim p w) → ¬AlgebraicIndependent (Base (Sum.elim p (state (full k) w s))) (coord (pin w t j))) :
    ∃ K d : ℕ, ∀ (G : Graph k) (p : b → ℝ) (S : Finset G.I), S.Nonempty → S ⊆ G.rows → (∀ i ∈ S, H (Sum.elim p (G.w i))) →
      ∃ e ∈ S, ∃ W : PlanePoly, W ≠ 0 ∧ W.totalDegree ≤ d ∧ ∃ T ⊆ S,
        S.card^2 ≤ K*G.n^2*T.card ∧ ∀ i ∈ T, ThreeCarriers.On W (pin (G.w i) t j) ∧
          ∃ a ∈ S, state (full k) (G.w a) s = state (full k) (G.w e) s ∧ state (full k) (G.w a) t = state (full k) (G.w i) t := by
  let I := Code (b ⊕ ↥(full k s)) (Fin 2)
  let pred (c : I) (z : b ⊕ Slot k → ℝ) := c.Hit (Sum.elim (z ∘ Sum.inl) (state (full k) (z ∘ Sum.inr) s)) (coord (pin (z ∘ Sum.inr) t j))
  have rp (c : I) : Regular (pred c) := by apply c.regular; rintro (i|i) <;> exact Read.var _; intro q; fin_cases q <;> exact Read.var _
  obtain ⟨M,hM⟩ := finite_menu reg rp (fun z h ↦ by
    have eq : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by funext i; cases i <;> rfl
    exact Code.of_dependent _ _ (rank _ _ (eq ▸ h)))
  refine ⟨M.card^2*2,M.sup Code.degree,?_⟩; intro G p S hs sub h
  let A (c : I) := S.filter fun i ↦ pred c (Sum.elim p (G.w i))
  have cov : S ⊆ M.biUnion A := by intro i hi; obtain ⟨c,hc,ok⟩ := hM _ (h i hi); exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨hi,ok⟩⟩
  obtain ⟨i,hi⟩ := hs; obtain ⟨_,hm,_⟩ := hM _ (h i hi)
  obtain ⟨c,hc,maxi⟩ := exists_max_image M (fun c ↦ (A c).card) ⟨_,hm⟩
  have large := (card_le_card cov).trans (card_biUnion_le_card_mul M A (A c).card maxi)
  have pos : (A c).Nonempty := card_pos.mp (Nat.pos_of_ne_zero (fun hz ↦ (Nat.not_lt_of_ge large) (by simpa [hz] using card_pos.mpr ⟨i,hi⟩)))
  have subA : A c ⊆ G.rows := (filter_subset ..).trans sub
  let x a i := state (full k) (G.w i) a
  have size (a) : ((A c).image (x a)).card ≤ G.n := (card_le_card (image_mono _ subA)).trans (G.size a)
  have pair (u v) : ((A c).filter fun i ↦ x s i=u ∧ x t i=v).card ≤ 2 := by
    apply (card_le_card (t := G.rows.filter fun i ↦ state (full k) (G.w i) s=u ∧ state (full k) (G.w i) t=v) ?_).trans (G.pair s t ne u v)
    intro i hi; exact mem_filter.mpr ⟨subA (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  obtain ⟨e,he,T,ht,nbr,each⟩ := actual_anchor (A c) pos (x s) (x t) (size s) (size t) pair
  let p' := Sum.elim p (x s e)
  have eqn (a) (ha : a ∈ A c) : c.Hit (Sum.elim p (x s a)) (coord (pin (G.w a) t j)) := (mem_filter.mp ha).2
  refine ⟨e,(mem_filter.mp he).1,c.poly p',(eqn e he).1,(c.deg p').trans (le_sup hc),T,ht.trans (filter_subset ..),?_,?_⟩
  · calc S.card^2 ≤ (M.card*(A c).card)^2 := Nat.pow_le_pow_left large _
         _ = M.card^2*(A c).card^2 := mul_pow ..
         _ ≤ M.card^2*(2*G.n^2*T.card) := Nat.mul_le_mul_left _ nbr
         _ = _ := by ring
  · intro i hi; obtain ⟨a,ha,ea,et⟩ := each i hi
    refine ⟨?_,a,(mem_filter.mp ha).1,ea,et⟩
    have hit := (eqn a ha).2; rw [ea] at hit
    have same : pin (G.w a) t j = pin (G.w i) t j := congrArg (statePoint t j) et
    rw [same] at hit; exact hit

end
end PacketStrata.Physical
