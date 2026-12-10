import FormalConjecturesUtil

/-! A polynomial bound for bipartiteness on a vertex set near finitely many centers.
The finite witness retains one walk of each parity between each pair of centers,
when there is a short enough such walk. -/

open SimpleGraph

namespace E74

private theorem walk_color_parity {V : Type*} {G : SimpleGraph V} (c : V → Bool)
    {W : Finset V} (hc : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → c x ≠ c y) {u v : V}
    (p : G.Walk u v) (hp : ∀ z ∈ p.support, z ∈ W) :
    (p.length + (c u).toNat) % 2 = (c v).toNat := by
  induction p with
  | @nil x => cases c x <;> simp
  | @cons u v w h p ih =>
    have hne := hc u (hp _ (by simp)) v (hp _ (by simp [p.start_mem_support])) h
    have hi := ih (fun z hz => hp _ (by simp [hz]))
    simp only [Walk.length_cons]
    cases ha : c u <;> cases hb : c v <;> cases hw : c w <;> simp only [ha,hb,hw,Bool.toNat_true,Bool.toNat_false] at hne hi ⊢ <;> first | contradiction | omega

/-- The vertex budget needed to check all relevant path constraints. -/
def polyCoverBound (r s : ℕ) : ℕ := (s * s * 2) * (2*r + 2)

/-- If all sufficiently small finite sets are two-colorable, then so is any union
of finitely many bounded-radius balls (and any subset thereof). -/
theorem polyCoverColor {V : Type*} (G : SimpleGraph V) (S : Set V) (T : Finset V) (r : ℕ)
    (hcov : ∀ x ∈ S, ∃ y ∈ T, ∃ p : G.Walk x y, p.length ≤ r)
    (hloc : ∀ W : Finset V, W.card ≤ polyCoverBound r T.card → ∃ c : V → Bool,
      ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → c x ≠ c y) :
    ∃ c : V → Bool, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y := by
  classical
  let I := T × T × Fin 2
  let Can (i : I) := ∃ p : G.Walk (i.1 : V) (i.2.1 : V), p.length ≤ 2*r + 1 ∧ p.length % 2 = i.2.2.val
  let ws (i : I) : Finset V := if hi : Can i then hi.choose.support.toFinset else ∅
  let W := Finset.univ.biUnion ws
  have hws (i : I) : (ws i).card ≤ 2*r+2 := by
    by_cases hi : Can i
    · dsimp only [ws]; rw [dif_pos hi]
      calc hi.choose.support.toFinset.card ≤ hi.choose.support.length := List.toFinset_card_le _
        _ = hi.choose.length + 1 := hi.choose.length_support
        _ ≤ 2*r+2 := by have := hi.choose_spec.1; omega
    · simp [ws, hi]
  have hW : W.card ≤ polyCoverBound r T.card := by
    calc W.card ≤ ∑ i : I, (ws i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : I, (2*r+2) := Finset.sum_le_sum (fun i _ => hws i)
      _ = polyCoverBound r T.card := by simp [I, polyCoverBound, Nat.mul_assoc]
  obtain ⟨c, hc⟩ := hloc W hW
  have constraints (a b : T) (p : G.Walk (a : V) (b : V)) (hp : p.length ≤ 2*r+1) :
      (p.length + (c (a:V)).toNat) % 2 = (c (b:V)).toNat := by
    let i : I := (a, b, ⟨p.length % 2, Nat.mod_lt _ (by decide)⟩)
    have hi : Can i := ⟨p,hp,rfl⟩
    have hq : ∀ z ∈ hi.choose.support, z ∈ W := by
      intro z hz
      apply Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
      simpa [ws, hi] using hz
    have hcol := walk_color_parity c hc hi.choose hq
    have hlen : hi.choose.length % 2 = p.length % 2 := hi.choose_spec.2
    change (hi.choose.length + (c (a : V)).toNat) % 2 = (c (b : V)).toNat at hcol
    omega
  choose a ha p hp using hcov
  let d (x : V) : Bool := if h : x ∈ S then decide (((p x h).length + (c (a x h)).toNat) % 2 = 0) else false
  refine ⟨d, ?_⟩
  intro x hx y hy hxy he
  let q := ((p x hx).reverse.concat hxy).append (p y hy)
  have hqc := constraints ⟨_,ha x hx⟩ ⟨_,ha y hy⟩ q (by
    simp only [q, Walk.length_append, Walk.length_concat, Walk.length_reverse]
    have := hp x hx; have := hp y hy; omega)
  simp only [q, Walk.length_append, Walk.length_concat, Walk.length_reverse] at hqc
  simp only [d, dif_pos hx, dif_pos hy, decide_eq_decide] at he
  omega

end E74
