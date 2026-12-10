import Submission.HNGeom.GridFill
import Mathlib.Tactic.Abel

/-! # Scalar edge flux on a square grid of walks

Every grid edge can be replaced by a finite walk (including repeated vertices).
The four walks around each square are taken in its own chart graph. The underlying
edge weights are shared by all charts. A weight zero on chart triangles sums to
zero on the boundary of the grid. This formulation does not triangulate the plane
or select straight edges between representatives of colour regions.
-/
namespace GridParity
open GridFill
open scoped BigOperators
variable {A : Type*} [DecidableEq A]

/-- The intermediate vertices of a path lie in a chart; both endpoints are included. -/
def Carried (G : SimpleGraph A) (S : Finset A) (a : A) (l : List A) (b : A) : Prop :=
  WalkOK G a l b ∧ ((a :: l) ++ [b]).toFinset ⊆ S

namespace Carried
variable {G : SimpleGraph A} {S : Finset A} {a b c : A} {l m : List A}
theorem append (p : Carried G S a l b) (q : Carried G S b m c) :
    Carried G S a (l ++ b :: m) c := by
  refine ⟨(walkOK_append ..).mpr ⟨p.1,q.1⟩, ?_⟩
  intro x hx
  have hor : x ∈ ((a :: l) ++ [b]).toFinset ∨ x ∈ ((b :: m) ++ [c]).toFinset := by
    simp at hx ⊢; tauto
  exact hor.elim (fun h => p.2 h) (fun h => q.2 h)

theorem reverse (p : Carried G S a l b) : Carried G S b l.reverse a := by
  refine ⟨?_,?_⟩
  · have h := (walkOK_iff_isChain ..).mp p.1
    have h' : List.IsChain (fun (u v : A) => v = u ∨ G.Adj v u) ((a :: l) ++ [b]) :=
      h.imp (fun _ _ hv => hv.imp Eq.symm (fun t => t.symm))
    have h'' := List.isChain_reverse.mpr h'
    rw [walkOK_iff_isChain]; simpa [List.reverse_append] using h''
  · intro x hx
    apply p.2; simp at hx ⊢; tauto
end Carried

/-- Sum of a binary edge cost along a non-closed path. -/
def pathCost (w : A → A → ZMod 2) (a : A) (l : List A) (b : A) : ZMod 2 :=
  match l with
  | [] => w a b
  | z :: zs => w a z + pathCost w z zs b

omit [DecidableEq A] in
theorem pathCost_append (w : A → A → ZMod 2) (a : A) (l : List A) (b : A) (r : List A) (c : A) :
    pathCost w a (l ++ b :: r) c = pathCost w a l b + pathCost w b r c := by
  induction l generalizing a with
  | nil => rfl
  | cons z zs ih => simp only [List.cons_append,pathCost,ih,add_assoc]

omit [DecidableEq A] in
theorem pathCost_reverse (w : A → A → ZMod 2) (h : ∀ a b, w a b = w b a) (a : A) (l : List A) (b : A) :
    pathCost w b l.reverse a = pathCost w a l b := by
  induction l generalizing a with
  | nil => exact h b a
  | cons z zs ih =>
    rw [List.reverse_cons, pathCost_append, ih]
    simp only [pathCost, h z a, add_comm (w a z)]

/-- Choose one of the two orientations of each pair. The subsequent evaluation
is independent of this choice for symmetric weights. -/
noncomputable def unoriented (w : A → A → ZMod 2) (s : Finset A) : ZMod 2 := by
  classical exact if h : ∃ p : A × A, ({p.1, p.2} : Finset A) = s then w h.choose.1 h.choose.2 else 0

theorem unoriented_pair (w : A → A → ZMod 2) (ws : ∀a b, w a b = w b a) (a b : A) :
    unoriented w {a,b} = w a b := by
  classical
  have h : ∃ p : A × A, ({p.1,p.2} : Finset A) = {a,b} := ⟨(a,b),rfl⟩
  rw [unoriented, dif_pos h]
  have he := h.choose_spec
  rw [← Finset.coe_inj] at he
  obtain (⟨h1,h2⟩ | ⟨h1,h2⟩) : h.choose.1 = a ∧ h.choose.2 = b ∨ h.choose.1 = b ∧ h.choose.2 = a := by
    apply Set.pair_eq_pair_iff.mp; simpa using he
  · rw [h1,h2]
  · rw [h1,h2,ws]

noncomputable def evalCost [Fintype A] (w : A → A → ZMod 2) : Chain A →+ ZMod 2 where
  toFun X := ∑ s : Finset A, unoriented w s * X s
  map_add' A B := by simp [mul_add, Finset.sum_add_distrib]
  map_zero' := by simp

theorem evalCost_edge [Fintype A] (w : A → A → ZMod 2) (ws : ∀a b, w a b = w b a)
    (wz : ∀a, w a a = 0) (a b : A) : evalCost w (edge a b) = w a b := by
  classical
  by_cases h : a=b
  · subst b; simp [wz]
  · simp [evalCost, edge, h, Pi.single_apply, mul_ite, unoriented_pair w ws]

theorem evalCost_path [Fintype A] (w : A → A → ZMod 2) (ws : ∀a b, w a b = w b a)
    (wz : ∀a, w a a = 0) (a : A) (l : List A) (b : A) :
    evalCost w (pathEdges a l b) = pathCost w a l b := by
  induction l generalizing a with
  | nil => exact evalCost_edge w ws wz a b
  | cons z zs ih => simp [pathEdges, pathCost, evalCost_edge w ws wz, ih]

theorem cost_eq_zero_of_fill [Fintype A] (w : A → A → ZMod 2) (ws : ∀a b, w a b = w b a)
    (wz : ∀a, w a a = 0) {G : SimpleGraph A} {T : Finset A} {a : A} {l : List A}
    (p : Carried G T a l a) (hn : T.card ≤ 4) (hc : NoChordlessFour G T)
    (ht : ∀ {a b c}, a∈T → b∈T → c∈T → G.Adj a b → G.Adj b c → G.Adj c a → w a b + w b c + w c a = 0) :
    pathCost w a l a = 0 := by
  classical
  have hs : (a :: l).toFinset ⊆ T := fun x hx => p.2 (by simpa using List.mem_toFinset.mp hx)
  obtain ⟨ts, ha, he⟩ := fill_loop hn hc hs p.1
  rw [← evalCost_path w ws wz, ← he, map_list_sum, List.map_map]
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨t, ht', rfl⟩ := List.mem_map.mp hz
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := ha t ht'
  simpa [Function.comp_apply, triBound, evalCost_edge w ws wz] using ht (hs h1) (hs h2) (hs h3) h4 h5 h6

/-- One square-cell flux vanishes in its own local chart. Opposite paths supplied
here and in neighboring squares use the SAME orientation. -/
theorem cellZero [Fintype A] (w : A → A → ZMod 2) (ws : ∀a b, w a b = w b a)
    (wz : ∀a, w a a = 0) {G : SimpleGraph A} {T : Finset A}
    (hn : T.card ≤ 4) (hc : NoChordlessFour G T)
    (ht : ∀ {a b c}, a∈T → b∈T → c∈T → G.Adj a b → G.Adj b c → G.Adj c a → w a b + w b c + w c a = 0)
    {a b c d : A} {h r t l : List A}
    (hh : Carried G T a h b) (hr : Carried G T b r c)
    (hT : Carried G T d t c) (hl : Carried G T a l d) :
    pathCost w a h b + pathCost w b r c + pathCost w d t c + pathCost w a l d = 0 := by
  have eq := cost_eq_zero_of_fill w ws wz (hh.append (hr.append (hT.reverse.append hl.reverse))) hn hc ht
  simpa only [pathCost_append,pathCost_reverse w ws,add_assoc] using eq

/-- Characteristic-two telescoping on a single row. -/
theorem telescope2 (f : ℕ → ZMod 2) (n : ℕ) :
    (∑ i ∈ Finset.range n, (f i + f (i+1))) = f 0 + f n := by
  induction n with
  | zero => simp [ZModModule.add_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    calc _ = (f n + f n) + (f 0 + f (n+1)) := by ac_rfl
         _ = _ := by rw [ZModModule.add_self, zero_add]

/-- Discrete Stokes with F₂ coefficients. -/
theorem boundaryZero (n : ℕ) (h v : ℕ → ℕ → ZMod 2)
    (hc : ∀ i<n, ∀ j<n, h i j + v (i+1) j + h i (j+1) + v i j = 0) :
    (∑ i∈Finset.range n, h i 0) + (∑ i∈Finset.range n, v n i) +
      (∑ i∈Finset.range n, h i n) + (∑ i∈Finset.range n, v 0 i) = 0 := by
  have hcsum : (∑ i∈Finset.range n, ∑ j∈Finset.range n,
     ((h i j + h i (j+1)) + (v i j + v (i+1) j))) = 0 := by
    apply Finset.sum_eq_zero; intro i hi; apply Finset.sum_eq_zero; intro j hj
    calc _ = h i j + v (i+1) j + h i (j+1) + v i j := by ac_rfl
         _ = _ := hc _ (Finset.mem_range.mp hi) _ (Finset.mem_range.mp hj)
  simp only [Finset.sum_add_distrib] at hcsum
  have hrow (a : ℕ → ℕ → ZMod 2) (i : ℕ) :
      (∑ j∈Finset.range n,a i j) + (∑ j∈Finset.range n,a i (j+1)) = a i 0 + a i n := by
    simpa [Finset.sum_add_distrib] using telescope2 (a i) n
  have hcol (a : ℕ → ℕ → ZMod 2) (j : ℕ) :
      (∑ i∈Finset.range n,a i j) + (∑ i∈Finset.range n,a (i+1) j) = a 0 j + a n j := by
    simpa [Finset.sum_add_distrib] using telescope2 (fun i => a i j) n
  rw [Finset.sum_comm (f := fun i j => v i j), Finset.sum_comm (f := fun i j => v (i+1) j)] at hcsum
  rw [← Finset.sum_add_distrib (f := fun i => ∑ j∈Finset.range n,h i j) (g := fun i => ∑ j∈Finset.range n,h i (j+1)),
      ← Finset.sum_add_distrib (f := fun j => ∑ i∈Finset.range n,v i j) (g := fun j => ∑ i∈Finset.range n,v (i+1) j)] at hcsum
  simp only [hrow,hcol,Finset.sum_add_distrib] at hcsum
  convert hcsum using 1; ac_rfl

end GridParity
