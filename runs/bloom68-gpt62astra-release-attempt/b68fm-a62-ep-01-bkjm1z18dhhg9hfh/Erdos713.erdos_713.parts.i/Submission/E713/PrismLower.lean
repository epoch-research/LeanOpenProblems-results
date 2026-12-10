import Submission.E713.PrismAEDefs
import Submission.E713.TernaryLower
import Submission.E713.GridDips
import Submission.E713.PLODipOrders

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Ternary peaks for the split prism

The two-witness sum law excludes the fixed graph `J` from the ternary
construction. Hence a pure power law for `E J` would force a lower bound at
all large orders, including the test orders constructed in `PLODipOrders`.
-/

open SimpleGraph Filter Topology
open scoped Classical

namespace Erdos713Partial.Prism

/-- Subtract the equations on opposite rails. At an intact rung its common
letter cancels, so the difference of the two mover labels changes sign. The
cycle has even length, hence the two movers also cancel at the split rung. -/
theorem split_labels_eq {A : Type*} [AddCommGroup A] (L : Row → A)
    (eqn : ∀ s, L (p0 s) + L (p1 s) + L (p2 s) = 0) :
    L (.inr (some 63)) = L (.inr none) := by
  let mover (b : Bool) (i : Ix) := L (.inl (b,i))
  let d (n : ℕ) := mover false (Fin.ofNat 64 n) - mover true (Fin.ofNat 64 n)
  have step (n : ℕ) (hn : n < 63) : d (n+1) = -d n := by
    let i := Fin.ofNat 64 n
    have hi : i ≠ 63 := by
      intro h
      have hv := congrArg Fin.val h
      change n % 64 = 63 at hv
      rw [Nat.mod_eq_of_lt (by omega)] at hv
      omega
    have nonsplit (b : Bool) : (b,i) ≠ (true,63) := fun e ↦ hi (congrArg Prod.snd e)
    have rail (b : Bool) : mover b i + mover b (i+1) + L (.inr (some i)) = 0 := by
      simpa only [p0, p1, p2, if_neg (nonsplit b)] using eqn (b,i)
    have hs : Fin.ofNat 64 (n+1) = i+1 := (Fin.ofNat_add n (1 : Ix)).symm
    simp only [d, hs]
    change mover false (i+1) - mover true (i+1) = -(mover false i - mover true i)
    linear_combination (norm := abel) rail false - rail true
  have evenSteps (j : ℕ) (hj : j ≤ 31) : d (2*j) = d 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.mul_succ, show 2*j+2 = (2*j+1)+1 by omega, step (2*j+1) (by omega),
        step (2*j) (by omega), neg_neg, ih (by omega)]
  have close : d 63 = -d 0 := (step 62 (by decide)).trans (congrArg Neg.neg (evenSteps 31 le_rfl))
  have last₀ : mover false 63 + mover false 0 + L (.inr (some 63)) = 0 :=
    eqn (false,63)
  have last₁ : mover true 63 + mover true 0 + L (.inr none) = 0 :=
    eqn (true,63)
  change mover false 63 - mover true 63 = -(mover false 0 - mover true 0) at close
  linear_combination (norm := abel) last₀ - last₁ - close

private lemma triple_distinct (s : Branch) : p0 s ≠ p1 s ∧ p0 s ≠ p2 s ∧ p1 s ≠ p2 s := by
  obtain ⟨b,i⟩ := s
  refine ⟨?_, Sum.inl_ne_inr, Sum.inl_ne_inr⟩
  intro he
  have hi : i = i+1 := congrArg Prod.snd (Sum.inl.inj he)
  exact (by decide : (0 : Ix) ≠ 1) (add_left_cancel ((add_zero i).trans hi))

/-- A copy of the prism would provide the two distinct witnesses for every
branch equation and assign different labels to the two split endpoints. -/
theorem prism_free_of_tripleSum {V A : Type*} [AddCommGroup A] (G : SimpleGraph V)
    (val : V → A) (hinj : Function.Injective val) (h : TripleSum G val) : J.Free G := by
  rintro ⟨f⟩
  let row (r : Row) := f (.inl r)
  have hr : Function.Injective row := fun _ _ e ↦ Sum.inl.inj (f.injective e)
  have eqn (s : Branch) : val (row (p0 s)) + val (row (p1 s)) + val (row (p2 s)) = 0 := by
    let w (b : Bool) := f (.inr (s,b))
    have adj (b : Bool) {r : Row} (hf : flag r s) : G.Adj (row r) (w b) :=
      f.toHom.map_rel' (show J.Adj (.inl r) (.inr (s,b)) from hf)
    have hw : w false ≠ w true := fun e ↦
      Bool.false_ne_true (congrArg Prod.snd (Sum.inr.inj (f.injective e)))
    obtain ⟨h₀₁,h₀₂,h₁₂⟩ := triple_distinct s
    exact h _ _ _ (w false) (w true) (hr.ne h₀₁) (hr.ne h₀₂) (hr.ne h₁₂) hw
      (adj _ (.inl rfl)) (adj _ (.inr (.inl rfl))) (adj _ (.inr (.inr rfl)))
      (adj _ (.inl rfl)) (adj _ (.inr (.inl rfl))) (adj _ (.inr (.inr rfl)))
  exact Option.some_ne_none _ (Sum.inr.inj (hr (hinj (split_labels_eq (val ∘ row) eqn))))

/-- The characteristic-three graph at order `gridScale k` is `J`-free. Its
minimum degree is at least `3^(k+1)-1`; the degree sum counts each edge twice. -/
theorem prism_peak_lower (k : ℕ) : gridScale k * (3^(k+1)-1) ≤ 2 * E J (gridScale k) := by
  let F := GaloisField 3 (k+1)
  let : Fintype F := Fintype.ofFinite F
  let G := Ternary.graph F
  have hc : Fintype.card (Ternary.Vertex F) = gridScale k := by
    rw [← Nat.card_eq_fintype_card]; exact Ternary.card_vertex k
  have hF : Fintype.card F = 3^(k+1) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 3 _ (Nat.succ_ne_zero k)
  have hf : J.Free G :=
    prism_free_of_tripleSum G id Function.injective_id (Ternary.tripleSum (F := F))
  rw [← hc, ← hF]
  calc
    _ = ∑ _v : Ternary.Vertex F, (Fintype.card F - 1) := by simp
    _ ≤ ∑ v, G.degree v := Finset.sum_le_sum fun v _ ↦ Ternary.degree_lower v
    _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    _ ≤ _ := Nat.mul_le_mul_left 2 (card_edgeFinset_le_extremalNumber hf)

/-- Rows and witnesses give the two colors of `J` itself. -/
theorem prism_isBipartite : J.IsBipartite := by
  refine ⟨Coloring.mk (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) ?_⟩
  rintro (r | ⟨s,b⟩) (r' | ⟨s',b'⟩) hadj
  · exact False.elim hadj
  · exact Fin.zero_ne_one
  · exact Fin.zero_ne_one.symm
  · exact False.elim hadj

theorem prism_two_edges : 2 ≤ J.edgeFinset.card := by
  let s : Branch := (false,0)
  let v : Vertex := .inl (p0 s)
  refine le_trans ?_ (J.degree_le_card_edgeFinset v)
  rw [← J.card_neighborFinset_eq_degree]
  apply Finset.one_lt_card.mpr
  refine ⟨.inr (s,false), ?_, .inr (s,true), ?_, ?_⟩
  · rw [mem_neighborFinset]; exact Or.inl rfl
  · rw [mem_neighborFinset]; exact Or.inl rfl
  · exact fun e ↦ Bool.false_ne_true (congrArg Prod.snd (Sum.inr.inj e))

/-- Transport the fixed prism to `Fin` to instantiate the universal claim. -/
theorem fullClaim_prism (h : FullClaim) : PowerLaw (E J) := by
  let e := J.overFinIso rfl
  have he : E J = E (J.overFin rfl) := funext fun _ ↦ extremalNumber_congr_right e
  rw [he]
  apply h
  · exact (colorable_congr e).mp prism_isBipartite
  · rw [← e.card_edgeFinset_eq]
    exact prism_two_edges

/-- Under `FullClaim`, every strictly subpeak coefficient is an eventual lower
bound at all orders, not only on the grid. -/
theorem fullClaim_prism_eventual (h : FullClaim) {b : ℝ} (hb : b < Real.sqrt 3 / 2) :
    ∀ᶠ n : ℕ in atTop, b < (E J n : ℝ) / (n : ℝ)^(3/2 : ℝ) :=
  gridScale_forces_eventual prism_peak_lower (fullClaim_prism h) hb

end Erdos713Partial.Prism
