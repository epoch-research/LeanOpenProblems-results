import Submission.RLCleanLift

/-! # Clean position arrays yield ordinary short-pole routes at the finite scale -/
namespace Erdos571.RLClean
open SimpleGraph Finset
variable {I V U : Type*}

def xPos (k : ℕ) : Fin (k+3) := 0
def yPos (k : ℕ) : Fin (k+3) := ⟨k+2, by omega⟩
def aPos (k : ℕ) : Fin (k+3) := ⟨1, by omega⟩
def bPos (k : ℕ) : Fin (k+3) := ⟨k+1, by omega⟩
def wPos {k : ℕ} (i : Fin (k-1)) : Fin (k+3) := ⟨i.val+2, by omega⟩
def ePos {k : ℕ} (i : Fin (k+1)) : Fin (k+3) := ⟨i.val+1, by omega⟩

/-- The ordinary ex bound needed only for hosts of order at most `2*D`.
The arrays have k+3 vertices (first/last poles). The interiors are already selected
as globally distinct by `select_occurrences`, not just distinct at a specific branch. -/
theorem lift_selected_arrays [Fintype I] [Fintype V] {H : SimpleGraph U} {G : SimpleGraph V}
    [DecidableRel G.Adj] (k : ℕ) (hk : 0 < k) (D : ℕ) (side : U → Bool)
    (hc : H.Preconnected) (hs : ∀ ⦃u v⦄, H.Adj u v → side u ≠ side v)
    (path : I → Fin (k+3) → V) (x y : V) (χ : V → Fin (k+3))
    (hcol : ∀ i j, χ (path i j) = j)
    (hends : ∀ i, path i (xPos k) = x ∧ path i (yPos k) = y)
    (hpair : Function.Injective fun i => (path i (aPos k), path i (bPos k)))
    (hwire : Function.Injective fun a : I × Fin (k-1) => path a.1 (wPos a.2))
    (hadj : ∀ i (j : Fin (k+2)), G.Adj (path i j.castSucc) (path i j.succ))
    (hxD : G.degree x ≤ D) (hyD : G.degree y ≤ D)
    (hex : ∀ m ≤ 2*D, extremalNumber m H < Fintype.card I) : Nonempty (RLRoute H side k G) := by
  classical
  obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I from (Nat.zero_le _).trans_lt (hex 0 (by omega)))
  have hx := (congrArg χ (hends a₀).1).symm.trans (hcol a₀ (xPos k))
  have hy := (congrArg χ (hends a₀).2).symm.trans (hcol a₀ (yPos k))
  let L := sel (G.neighborFinset x) (fun z => χ z = aPos k)
  let R := sel (G.neighborFinset y) (fun z => χ z = bPos k)
  let W := L ∪ R
  have hn : aPos k ≠ bPos k := by intro h; have := congrArg Fin.val h; simp [aPos,bPos] at this; omega
  have hmemL (i : I) : path i (aPos k) ∈ L := by
    refine mem_sel.mpr ⟨(G.mem_neighborFinset x _).mpr ?_, hcol i _⟩
    rw [←(hends i).1]; exact hadj i 0
  have hmemR (i : I) : path i (bPos k) ∈ R := by
    refine mem_sel.mpr ⟨(G.mem_neighborFinset y _).mpr ?_, hcol i _⟩
    rw [←(hends i).2]; exact (hadj i (Fin.last (k+1))).symm
  let le (i : I) : ↥W := ⟨_,mem_union_left _ (hmemL i)⟩
  let ri (i : I) : ↥W := ⟨_,mem_union_right _ (hmemR i)⟩
  let t (w : ↥W) : Bool := decide (w.val ∈ R)
  let pole : Bool ↪ V := ⟨fun b => bif b then y else x, by
    intro a b e
    have hxy : x ≠ y := fun h => by
      have hh := hx.symm.trans ((congrArg χ h).trans hy)
      have := congrArg Fin.val hh
      simp [xPos, yPos] at this
    cases a <;> cases b <;> simp_all⟩
  have pfalse : pole false = x := rfl
  have ptrue : pole true = y := rfl
  let wire : (I × Fin (k-1)) ↪ V := ⟨fun a => path a.1 (wPos a.2),hwire⟩
  have hwc (w : ↥W) : χ w = aPos k ∨ χ w = bPos k := by
    rcases mem_union.mp w.property with hw | hw
    · exact Or.inl (mem_sel.mp hw).2
    · exact Or.inr (mem_sel.mp hw).2
  have boundL : #L ≤ D := (card_le_card (sel_subset ..)).trans ((G.card_neighborFinset_eq_degree x).le.trans hxD)
  have boundR : #R ≤ D := (card_le_card (sel_subset ..)).trans ((G.card_neighborFinset_eq_degree y).le.trans hyD)
  have hW : Fintype.card ↥W ≤ 2*D := by
    rw [Fintype.card_coe]
    have := card_union_le L R
    dsimp [W]; omega
  apply route_of_cleanLink (W := ↥W) (I := I) _ hc hs (hex _ hW)
  refine { branch := Function.Embedding.subtype _, side := t, pole := pole,
           left := le, right := ri, pairInj := ?_, sideL := ?_, sideR := ?_, wire := wire,
           chain := fun i j => path i (ePos j), left_eq := fun _ => rfl, right_eq := fun _ => rfl,
           middle := fun _ _ => rfl, step := fun i j => hadj i ⟨j.val+1,by omega⟩,
           bp := ?_, bw := ?_, pw := ?_, spoke := ?_ }
  · intro i j e
    apply hpair
    exact Prod.ext (congrArg (fun a : ↥W × ↥W => a.1.val) e) (congrArg (fun a : ↥W × ↥W => a.2.val) e)
  · intro i
    have hbad : (le i).val ∉ R := fun e => hn ((hcol i _).symm.trans (mem_sel.mp e).2)
    simp [t,hbad]
  · intro i; simpa [t,ri] using hmemR i
  · intro w b h
    have he := congrArg χ h
    change χ w = χ (pole b) at he
    rcases hwc w with hw | hw <;> cases b <;>
      simp [pfalse,ptrue,hw,hx,hy,aPos,bPos,xPos,yPos,Fin.ext_iff] at he
  · intro w a h
    have he := congrArg χ h
    change χ w = χ (path a.1 (wPos a.2)) at he
    rw [hcol] at he
    rcases hwc w with hw | hw <;> have hh := congrArg Fin.val (hw.symm.trans he) <;>
      simp [aPos,bPos,wPos] at hh <;> omega
  · intro b a h
    have he := congrArg χ h
    change χ (pole b) = χ (path a.1 (wPos a.2)) at he
    rw [hcol] at he
    cases b <;> simp [pfalse,ptrue,hx,hy] at he <;> have hh := congrArg Fin.val he <;>
      simp [xPos,yPos,wPos] at hh <;> omega
  · intro w
    change G.Adj (pole (t w)) w.val
    by_cases h : w.val ∈ R
    · simpa [t,pfalse,ptrue,h] using (G.mem_neighborFinset y _).mp (mem_sel.mp h).1
    · have hL : w.val ∈ L := (mem_union.mp w.property).resolve_right h
      simpa [t,pfalse,ptrue,h] using (G.mem_neighborFinset x _).mp (mem_sel.mp hL).1

/-- Pole and branch pair of an occurrence. -/
def occEnds {k : ℕ} (p : Fin (k+3) → V) : V × V := (p (xPos k),p (yPos k))
def occPair {k : ℕ} (p : Fin (k+3) → V) : V × V := (p (aPos k),p (bPos k))

/-- Finite clean-link theorem, in the exact receiving `RLRoute` language. No
constraints on `H` beyond its ordinary extremal number and proper, connected coloring.
`hwire` is the cap for a specified interior position with both poles fixed. -/
theorem route_of_clean_mass [Fintype V] [Nonempty V] {H : SimpleGraph U} {G : SimpleGraph V}
    [DecidableRel G.Adj] (k : ℕ) (hk : 0 < k) (D B C : ℕ) (side : U → Bool)
    (hc : H.Preconnected) (hs : ∀ ⦃u v⦄, H.Adj u v → side u ≠ side v)
    (s : Finset I) (p : I → Fin (k+3) → V) (hin : ∀ i ∈ s, Function.Injective (p i))
    (hadj : ∀ i ∈ s, ∀ j : Fin (k+2), G.Adj (p i j.castSucc) (p i j.succ))
    (hD : ∀ x, G.degree x ≤ D)
    (hpair : ∀ pq ab, #(sel (sel s fun i => occEnds (p i) = pq) fun i => occPair (p i) = ab) ≤ B)
    (hwire : ∀ pq (j : Fin (k-1)) z, #(sel (sel s fun i => occEnds (p i) = pq)
      fun i => p i (wPos j) = z) ≤ C)
    (hd : ∀ m ≤ 2*D, Fintype.card V^2 * (k+3)^(k+3) * B * C^(k-1) * extremalNumber m H < #s) :
    Nonempty (RLRoute H side k G) := by
  classical
  let wires := (univ : Finset (Fin (k-1))).image wPos
  have winj : Function.Injective (@wPos k) := by
    intro i j h; apply Fin.ext; have := congrArg Fin.val h; simp [wPos] at this; exact this
  have hw (j : Fin (k-1)) : wPos j ∈ wires := mem_image_of_mem _ (mem_univ _)
  have hcount : #wires = k-1 := by
    rw [show wires = _ from rfl,card_image_of_injective _ winj,card_univ,Fintype.card_fin]
  obtain ⟨pq,χ,t,ht,hpos,hpairs,hmid,hcard⟩ :=
    select_occurrences s p hin (occEnds ∘ p) (occPair ∘ p) wires B C hpair (fun pq j hj z => by
      obtain ⟨j',_,rfl⟩ := mem_image.mp hj
      exact hwire pq j' z)
  rw [Fintype.card_fin,hcount] at hcard
  refine lift_selected_arrays (I := ↥t) k hk D side hc hs (fun i => p i.val) pq.1 pq.2 χ
    (fun i => (hpos i.val i.property).2) (fun i => ?_) ?_ ?_
    (fun i => hadj _ (ht i.property)) (hD _) (hD _) (fun m hm => ?_)
  · have h := (hpos i.val i.property).1
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  · intro i j e
    exact Subtype.ext (hpairs i.property j.property e)
  · rintro ⟨i,a⟩ ⟨j,b⟩ e
    obtain ⟨h1,h2⟩ := hmid i.val i.property j.val j.property _ (hw a) _ (hw b) e
    exact Prod.ext (Subtype.ext h1) (winj h2)
  · rw [Fintype.card_coe]
    exact Nat.lt_of_mul_lt_mul_left ((hd m hm).trans_le hcard)

end Erdos571.RLClean
