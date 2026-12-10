import Submission.EGOneBatches
import Submission.EGOneSpokes
import Submission.EGOneGuests
import Submission.EGOneReduce
import Submission.EGOneHigh
import Submission.EGOneBank
import Submission.EGOneCombine

/-! # Graphs covered by vertices of polynomially large degree
Reserve a small bank of roots, reduce the root-free guest graph, and trim residual high degrees.
Paths with distinct root spokes can be closed in vertex-disjoint batches. Unused root edges and
trimmed high-degree edges are each paid for by the polynomially small cover bound.
-/
namespace EG.One

variable {V : Type*} [DecidableEq V]

/-- The integer-power small-cover bound, at one fixed exponent. -/
abbrev Small (V : Type*) [DecidableEq V] : Prop :=
  ∃ C : ℕ, ∀ (E : Finset (Sym2 V)) (S : Finset V) (n : ℕ), simple E → cover E S →
    (verts E).card ≤ n → S.card ^ 201 ≤ n ^ 200 → cost E ≤ C * n

/-- One-sided degree theorem, in precisely the form used by weighted Pósa localization. -/
theorem one_sided (hred : Red V) (hsmall : Small V) :
    ∃ C : ℕ, ∀ (E : Finset (Sym2 V)) (S : Finset V), simple E → cover E S →
      (∀ s ∈ S, (verts E).card ≤ 64 * (deg E s + 1)^2) → cost E ≤ C * (verts E).card := by
  classical
  obtain ⟨c, small⟩ := hsmall
  obtain ⟨k,a0,red⟩ := reduce_to_scale_a0 hred
  let m := max a0 1024
  refine ⟨m^100 + k + 2*c + 7, ?_⟩
  intro E S hs hc hmin
  let n := (verts E).card
  have cardE : E.card ≤ n*n := edge_card_le_square E
  change cost E ≤ _ * n
  by_cases hn : m^100 ≤ n
  · let a := Nat.nthRoot 100 n
    have hm : m ≤ a := (Nat.le_nthRoot_iff (by decide : 100 ≠ 0)).mpr hn
    have ha0 : a0 ≤ a := (le_max_left a0 1024).trans hm
    have ha : 1024 ≤ a := (le_max_right a0 1024).trans hm
    have ha' : 0 < a := by omega
    have hlow : a^100 ≤ n := Nat.pow_nthRoot_le (Or.inl (by decide : 100 ≠ 0))
    have hhi : n < (2*a)^100 := (Nat.lt_pow_nthRoot_add_one (by decide : 100 ≠ 0) n).trans_le
      (Nat.pow_le_pow_left (show a + 1 ≤ 2*a by omega) 100)
    obtain ⟨R, _, hRsmall,hRbill,hbank⟩ := get_bank E S a ha hlow hhi hmin
    let J := E.filter (fun (e : Sym2 V) ↦ ∀ r ∈ R, r ∉ e)
    have hJE : J ⊆ E := Finset.filter_subset _ _
    have hJnone : ∀ e ∈ J, ∀ z ∈ R, z ∉ e := fun _ he ↦ (Finset.mem_filter.mp he).2
    have hEJ : cover (E \ J) R := by
      intro e he
      have h := (Finset.mem_sdiff.mp he).2
      simpa [J, (Finset.mem_sdiff.mp he).1] using h
    have simpSub {A : Finset (Sym2 V)} (hA : A ⊆ E) : simple A := fun x h ↦ hs x (hA h)
    have sizeSub {A : Finset (Sym2 V)} (hA : A ⊆ E) : (verts A).card ≤ n :=
      Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ hA)
    obtain ⟨F,hFJ,hFc,hFsize⟩ := red J n a (simpSub hJE) (sizeSub hJE)
      ((Finset.card_le_card hJE).trans cardE) ha0 hlow hhi
    obtain ⟨G,hGF,Y,hYcov,hYsmall,hdeg⟩ := trim_heavy F n a ha hhi hFsize
    have hFE := hFJ.trans hJE
    have hGE := hGF.trans hFE
    have hFG : F \ G ⊆ E := Finset.sdiff_subset.trans hFE
    have costFG := small (F \ G) Y n (simpSub hFG) hYcov (sizeSub hFG) hYsmall
    have hGs : G.card ≤ n * a^3 := (Finset.card_le_card hGF).trans (hFsize.trans
      (Nat.mul_le_mul_left n (Nat.le_self_pow (by decide : 3 ≠ 0) a)))
    obtain ⟨P,hgu,hPc,hrest⟩ := guest_pack_tight G S n (a^3) (simpSub hGE)
      (fun e he ↦ hc e (hGE he)) (sizeSub hGE) (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ ha'.ne'))
      hGs hdeg
    have hnon : (verts E).Nonempty := Finset.card_pos.mp ((pow_pos ha' 100).trans_le hlow)
    have : Nonempty V := ⟨hnon.choose⟩
    obtain ⟨l,r,hr⟩ := route_spokes G E S R P _ _ hgu hGE
      (fun e he ↦ hJnone e (hFJ (hGF he))) hbank
    have budget : ∀ K ⊆ E, cover K R → cost K ≤ c*n := fun K hKE hKR ↦
      small K R n (simpSub hKE) hKR (sizeSub hKE) hRsmall
    have bill := combine E J F G R S P _ _ _ l r hJE hFJ hGF hJnone hEJ hgu hr budget
    have cyc := batch_cost hgu hr
    change _ ≤ n at hRbill
    rw [add_mul, add_mul, add_mul, mul_assoc] 
    omega
  · exact (cost_le_card E).trans (cardE.trans (Nat.mul_le_mul_right _ (by omega)))

end EG.One
