import Submission.OrderTourBlocks

/-! Pair an incoming incidence to the outgoing one in the following block at the
same vertex. The resulting permutation has at most one descending turn per vertex. -/
namespace EG.OrderTourAux

variable {E : ES} {S : VS}

private def advance (E : ES) (S : VS) : Equiv.Perm (Block E S) :=
  Equiv.sigmaCongrRight fun x => finRotate ((nb E S x).card / 2)

private def neighbor (hev : ∀ x ∈ S, Even (nb E S x).card) (b : Block E S) (s : Bool) : ℕ :=
  row hev b.1 (b.2,s)

private def Last (b : Block E S) := b.2.val + 1 = (nb E S b.1).card / 2

private theorem unique_last {b c : Block E S} (hh : b.1 = c.1) (hb : Last b) (hc : Last c) : b = c := by
  rcases b with ⟨x,i⟩; rcases c with ⟨y,j⟩
  change x = y at hh; subst y
  exact congrArg (Sigma.mk x) (Fin.ext (Nat.succ.inj (hb.trans hc.symm)))

private theorem rot_step {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    (finRotate n i).val = i.val + 1 := by
  cases n with
  | zero => exact i.elim0
  | succ n => exact congrArg Fin.val (finRotate_of_lt (show i.val < n by omega))

private theorem neighbor_lt (hev : ∀ x ∈ S, Even (nb E S x).card) (b : Block E S)
    (hl : ¬ Last b) (s t : Bool) : neighbor hev b s < neighbor hev (advance E S b) t := by
  have hi := b.2.isLt
  have hs : b.2.val + 1 < (nb E S b.1).card / 2 := by unfold Last at hl; omega
  apply ((nb E S b.1).orderEmbOfFin rfl).strictMono (a := twoIdx _ (hev _ b.1.2) (b.2,s))
    (b := twoIdx _ (hev _ b.1.2) (finRotate _ b.2,t))
  change 2 * b.2.val + s.toNat < 2 * (finRotate _ b.2).val + t.toNat
  rw [rot_step _ hs]
  cases s <;> cases t <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

/-- Read `v e` as the tail of the oriented edge `e`. Its head is `v (p e)`.
    Bad turns are indexed by their incoming edges. -/
theorem orderedPerm (h : On E S) (hev : ∀ x ∈ S, Even (nb E S x).card) :
    ∃ (p : Equiv.Perm ↥E) (v : ↥E → ℕ), (∀ e, ed (v e) (v (p e)) = e.val) ∧
      (Finset.univ.filter (fun e => v (p (p e)) < v e)).card ≤ S.card := by
  classical
  obtain ⟨t,hout,hin⟩ := orientation h hev
  let outB : ↥E ≃ Block E S := Equiv.ofBijective _ hout
  let inB : ↥E ≃ Block E S := Equiv.ofBijective _ hin
  let p := inB.trans ((advance E S).trans outB.symm)
  let v (e : E) := endpoint e (t e)
  let u (e : E) := endpoint e (!t e)
  have step (e : E) : outB (p e) = advance E S (inB e) := outB.apply_symm_apply _
  have link (e : E) : v (p e) = u e := congrArg (fun b : Block E S => b.1.val) (step e)
  refine ⟨p,v,fun e => (congrArg (ed (v e)) (link e)).trans (ed_ends (h _ e.2).1 _), ?_⟩
  let si (e : E) := (coords h hev (e,!t e)).2
  let so (e : E) := (coords h hev (e,t e)).2
  have ni (e : E) : neighbor hev (inB e) (si e) = v e := by
    exact (coord_neighbor h hev e (!t e)).trans (congrArg (endpoint e) (Bool.not_not _))
  have no (e : E) : neighbor hev (outB e) (so e) = u e := coord_neighbor h hev e (t e)
  have last_bad (e : E) (he : v (p (p e)) < v e) : Last (inB e) := by
    by_contra hl
    have hh := neighbor_lt hev (inB e) hl (si e) (so (p e))
    rw [ni, ← step e, no, ← link] at hh
    exact (Nat.lt_asymm he hh)
  apply Finset.card_le_card_of_injOn (fun e => (inB e).1.val) (fun e _ => (inB e).1.2)
  intro e he f hf hef
  apply inB.injective
  exact unique_last (Subtype.ext hef) (last_bad e (Finset.mem_filter.mp he).2)
    (last_bad f (Finset.mem_filter.mp hf).2)

end EG.OrderTourAux
