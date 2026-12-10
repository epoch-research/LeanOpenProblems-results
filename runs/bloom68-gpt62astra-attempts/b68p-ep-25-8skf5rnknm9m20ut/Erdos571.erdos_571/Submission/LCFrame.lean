import Submission.LCPaths
import Submission.LCShadow

/-! Realizing the ordinary shadow of a thinned, position-colored path family. -/
namespace E571.LC
open Finset SimpleGraph Function
variable {V : Type} {m : ℕ} {G : SimpleGraph V} {S : Finset (Seq V (m+3))}

structure Frame (G : SimpleGraph V) {m : ℕ} (S : Finset (Seq V (m+3))) where
  w : V
  w' : V
  color : V → Pos m
  path : ∀ p ∈ S, Path G p
  start : ∀ p ∈ S, p 0 = w
  finish : ∀ p ∈ S, p (.last (m+3)) = w'
  colored : ∀ p ∈ S, ∀ i, color (p i) = i
  compat : ∀ p ∈ S, ∀ q ∈ S, Clash p q → p = q

noncomputable def layerAt (S : Finset (Seq V (m+3))) (i : Pos m) : Finset V :=
  open Classical in S.image fun p ↦ p i

def portAt (S : Finset (Seq V (m+3))) (i : Pos m) (p : S) : layerAt S i :=
  ⟨p.val i, by classical exact mem_image_of_mem _ p.property⟩

private theorem Frame.layer_color (D : Frame G S) (i : Pos m) (x : layerAt S i) : D.color x = i := by
  classical
  obtain ⟨p, hp, hx⟩ := mem_image.mp x.property
  rw [← hx]
  exact D.colored p hp i

private theorem Frame.adj_left (D : Frame G S) (x : layerAt S (lpos m)) : G.Adj D.w x := by
  classical
  obtain ⟨p, hp, hx⟩ := mem_image.mp x.property
  rw [← hx, ← D.start p hp]
  exact (D.path p hp).2 (0 : Fin (m+3))

private theorem Frame.adj_right (D : Frame G S) (x : layerAt S (rpos m)) : G.Adj D.w' x := by
  classical
  obtain ⟨p, hp, hx⟩ := mem_image.mp x.property
  rw [← hx, ← D.finish p hp]
  exact ((D.path p hp).2 (Fin.last (m+2))).symm

private theorem Frame.pair_inj (D : Frame G S) :
    Injective (fun p : S ↦ (portAt S (lpos m) p, portAt S (rpos m) p)) := by
  intro p q h
  have hl : p.val (lpos m) = q.val (lpos m) := congrArg Subtype.val (congrArg Prod.fst h)
  have hr : p.val (rpos m) = q.val (rpos m) := congrArg Subtype.val (congrArg Prod.snd h)
  exact Subtype.ext (D.compat p.val p.property q.val q.property (Or.inl (Prod.ext hl.symm hr.symm)))

private theorem middle_interior {p : Seq V (m+3)} (hp : Path G p) :
    HR.Interior G (p (lpos m)) (p (rpos m)) (fun i ↦ p (ipos i)) := by
  let idx (k : Fin (m+1+1)) : Pos m := ⟨k.val+1, by omega⟩
  have hi : Injective idx := fun _ _ h ↦ Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))
  exact ⟨p ∘ idx, ⟨hp.1.comp hi, fun i ↦ hp.2 ⟨i.val+1, by omega⟩⟩, rfl, rfl, fun _ ↦ rfl⟩

/-- The two port layers, both caps, and every private vertex have the required
disjointness in the *physical* host, because equal vertices have equal position
colors. Injectivity within the private layer also uses conflict thinning. -/
private theorem Frame.realize (D : Frame G S) (hn : S.Nonempty) :
    Nonempty (Realization G m (portAt S (lpos m)) (portAt S (rpos m))) := by
  classical
  obtain ⟨p₀, hp₀⟩ := hn
  let X := layerAt S (lpos m)
  let Y := layerAt S (rpos m)
  let C (b : Bool) := if b then D.w' else D.w
  let cPos (b : Bool) : Pos m := if b then Fin.last (m+3) else 0
  have colC (b : Bool) : D.color (C b) = cPos b := by
    cases b
    · exact (congrArg D.color (D.start p₀ hp₀).symm).trans (D.colored p₀ hp₀ 0)
    · exact (congrArg D.color (D.finish p₀ hp₀).symm).trans (D.colored p₀ hp₀ _)
  have diff {x y : V} {i j : Pos m} (hx : D.color x = i) (hy : D.color y = j)
      (hne : i.val ≠ j.val) : x ≠ y := fun eq ↦ hne (congrArg Fin.val
        (hx.symm.trans ((congrArg D.color eq).trans hy)))
  have hcne : C false ≠ C true := diff (colC false) (colC true) (by simp [cPos])
  have hc : Injective C := by
    intro b c h
    cases b <;> cases c <;> first | rfl | exact (hcne h).elim | exact (hcne h.symm).elim
  let pts : (↥X ⊕ ↥Y) ↪ V := ⟨Sum.elim Subtype.val Subtype.val,
    Subtype.val_injective.sumElim Subtype.val_injective (fun x y ↦
      diff (D.layer_color (lpos m) x) (D.layer_color (rpos m) y) (by change 1 ≠ m+2; omega))⟩
  have colP (v : ↥X ⊕ ↥Y) : D.color (pts v) = (if side v then rpos m else lpos m) := by
    cases v with
    | inl x => exact D.layer_color _ x
    | inr y => exact D.layer_color _ y
  let ins (t : ↥S × Fin m) := t.1.val (ipos t.2)
  have colI (t : ↥S × Fin m) : D.color (ins t) = ipos t.2 := D.colored _ t.1.property _
  have hi : Injective ins := by
    rintro ⟨p,k⟩ ⟨q,j⟩ he
    have he' : ipos k = ipos j := (colI (p,k)).symm.trans ((congrArg D.color he).trans (colI (q,j)))
    have hkj : k = j := Fin.ext (Nat.add_right_cancel (congrArg Fin.val he'))
    subst j
    have hpq := D.compat _ p.property _ q.property (Or.inr ⟨k, he.symm⟩)
    exact Prod.ext (Subtype.ext hpq) rfl
  refine ⟨⟨⟨C, hc⟩, pts, ⟨ins, hi⟩, ?_, ?_, ?_, ?_, fun p ↦ middle_interior (D.path _ p.property)⟩⟩
  · intro b v
    apply diff (colC b) (colP v)
    cases b <;> cases v
    · change 0 ≠ 1; decide
    · change 0 ≠ m+2; omega
    · change m+3 ≠ 1; omega
    · change m+3 ≠ m+2; omega
  · intro b t
    apply diff (colC b) (colI t)
    cases b <;> simp [cPos, ipos]; omega
  · intro v t
    apply diff (colP v) (colI t)
    cases v
    · change 1 ≠ t.2.val+2; omega
    · change m+2 ≠ t.2.val+2; omega
  · rintro (x | y)
    · exact D.adj_left x
    · exact D.adj_right y

/-- The order of the shadow is at most the sum of the degrees of the caps, and
its size is at least the number of surviving paths. Apply the ordinary parent
estimate, using the lift to exclude a fit. -/
theorem Frame.bound [Fintype V] [DecidableRel G.Adj] (D : Frame G S) {P : Pat}
    (hsimple : Injective fun e : Fin P.e ↦ (P.left e, P.right e)) {K d Q : ℕ} {β : ℝ}
    (hb : 0 ≤ 1+β) (hdeg : ∀ v, G.degree v ≤ K*d) (hnr : ¬ Route P m G)
    (upper : ∀ {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (b : W → Bool), Proper H b → ¬ Fits P H b → (H.edgeFinset.card : ℝ) ≤ Q*(Fintype.card W : ℝ)^(1+β)) :
    (S.card : ℝ) ≤ Q * ((2*K*d : ℕ) : ℝ) ^ (1+β) := by
  classical
  by_cases hn : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨realize⟩ := D.realize hn
  let X := layerAt S (lpos m)
  let Y := layerAt S (rpos m)
  let H : SimpleGraph (↥X ⊕ ↥Y) := shadow (portAt S (lpos m)) (portAt S (rpos m))
  have he : S.card ≤ H.edgeFinset.card := by
    simpa only [Fintype.card_coe] using shadow_card _ _ D.pair_inj
  have hf : ¬ Fits P H side := fun hf ↦ hnr (lift_fit realize P hsimple hf)
  have cardAt (i : Pos m) (w : V) (h : ∀ x : layerAt S i, G.Adj w x.val) : (layerAt S i).card ≤ K*d := by
    have sub : layerAt S i ⊆ G.neighborFinset w := fun x hx ↦ (G.mem_neighborFinset w x).2 (h ⟨x,hx⟩)
    exact (card_le_card sub).trans ((G.card_neighborFinset_eq_degree w).le.trans (hdeg w))
  have order : Fintype.card (↥X ⊕ ↥Y) ≤ 2*K*d := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, mul_assoc, two_mul]
    exact Nat.add_le_add (cardAt _ _ D.adj_left) (cardAt _ _ D.adj_right)
  calc (S.card : ℝ) ≤ (H.edgeFinset.card : ℝ) := by exact_mod_cast he
       _ ≤ Q * (Fintype.card (↥X ⊕ ↥Y) : ℝ)^(1+β) := upper H side (shadow_proper ..) hf
       _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast order) hb)
         (Nat.cast_nonneg _)

end E571.LC
