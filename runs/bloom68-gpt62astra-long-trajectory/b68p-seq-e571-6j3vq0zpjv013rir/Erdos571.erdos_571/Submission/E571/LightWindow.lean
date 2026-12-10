import Submission.E571.LightThin

/-! The shadow is a finite simple bipartite pattern in its own right. Its
edges have globally private routes in the host and all its old vertices lie
in the two pinned neighborhoods. -/
namespace E571.Light
open Finset SimpleGraph Function
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma shadow_of_private {f : ℕ → ℕ} {k D : ℕ} (w : Window G f k) (hw : w.paths.Nonempty)
    (hk : 1 ≤ k) (hd : ∀ x, G.degree x ≤ D) {T : Finset (PathN G (k+2))}
    (ht : T ⊆ w.paths) (priv : Private T) :
    ∃ W : Pattern, Fintype.card W.V ≤ 2*D ∧ Fintype.card W.E = T.card ∧ Nonempty (Layout W k G) := by
  classical
  let A := T.image fun p => (connector p).start
  let B := T.image fun p => (connector p).finish
  let O := A ∪ B
  let a (p : T) : O := ⟨(connector p.val).start,mem_union_left _ (mem_image_of_mem _ p.prop)⟩
  let b (p : T) : O := ⟨(connector p.val).finish,mem_union_right _ (mem_image_of_mem _ p.prop)⟩
  let side (u : O) := decide ((w.role u.val).val = k+1)
  have hs₁ (p : T) : side (a p) = false := by simp [side,a,role_left w (ht p.prop),show k ≠ 0 by omega]
  have hs₂ (p : T) : side (b p) = true := by simp [side,b,role_right w (ht p.prop)]
  let W : Pattern := {
    V := O, E := T, a := a, b := b, side := side, side_a := hs₁, side_b := hs₂,
    edge_inj := by
      intro p q he; apply Subtype.ext; apply priv.pairs p.prop q.prop
      exact Prod.ext (congrArg (fun e : O × O => e.1.val) he) (congrArg (fun e : O × O => e.2.val) he) }
  have leftSp {p : PathN G (k+2)} (hp : p ∈ T) : G.Adj w.x (connector p).start :=
    (w.ends p (ht hp)).1 ▸ adj_left p
  have rightSp {p : PathN G (k+2)} (hp : p ∈ T) : G.Adj w.y (connector p).finish :=
    (w.ends p (ht hp)).2 ▸ adj_right p
  have ha : A ⊆ G.neighborFinset w.x := by
    intro z hz; obtain ⟨p,hp,rfl⟩ := mem_image.mp hz; exact (G.mem_neighborFinset ..).mpr (leftSp hp)
  have hb : B ⊆ G.neighborFinset w.y := by
    intro z hz; obtain ⟨p,hp,rfl⟩ := mem_image.mp hz; exact (G.mem_neighborFinset ..).mpr (rightSp hp)
  have hc : O.card ≤ 2*D := by
    rw [two_mul]; exact (card_union_le ..).trans (Nat.add_le_add ((card_le_card ha).trans (hd _)) ((card_le_card hb).trans (hd _)))
  refine ⟨W,(Fintype.card_coe O).le.trans hc,Fintype.card_coe T,?_⟩
  let pin (s : Bool) := if s then w.y else w.x
  let path (e : T) := connector e.val
  let middle (t : T × Fin (k-1)) := (path t.1).middle t.2
  let layer (z : V) := (w.role z).val
  obtain ⟨p,hp⟩ := hw
  have hx : layer w.x = 0 := (w.ends p hp).1 ▸ congrArg Fin.val (w.labels p hp 0)
  have hy : layer w.y = k+2 := (w.ends p hp).2 ▸ congrArg Fin.val (w.labels p hp (Fin.last _))
  have hpin (s : Bool) : layer (pin s) = 0 ∨ layer (pin s) = k+2 := by
    cases s; exact Or.inl hx; exact Or.inr hy
  have hold (z : O) : layer z.val = 1 ∨ layer z.val = k+1 := by
    rcases mem_union.mp z.prop with hz|hz <;> obtain ⟨p,hp,he⟩ := mem_image.mp hz <;> rw [← he]
    · exact Or.inl (role_left w (ht hp))
    · exact Or.inr (role_right w (ht hp))
  have hmid (t : T × Fin (k-1)) : layer (middle t) = t.2.val+2 := role_middle w (ht t.1.prop) t.2
  have hmInj : Injective middle := by
    intro t j he; apply Prod.ext
    · exact Subtype.ext (priv.interiors _ t.1.prop _ j.1.prop _ _ he)
    · have eq := congrArg layer he; rw [hmid,hmid] at eq; exact Fin.ext (by omega)
  have hpInj : Injective pin := by
    have hne : w.x ≠ w.y := by intro he; rw [he,hy] at hx; omega
    intro s t h; cases s <;> cases t <;> simp_all [pin]
  refine ⟨{
    old := fun z => z.val, pin := pin, path := path, src := fun _ => rfl, dst := fun _ => rfl
    spoke := ?_, inj := ?_ }⟩
  · intro u; change G.Adj (pin (decide ((w.role u.val).val = k+1))) u.val
    rcases mem_union.mp u.prop with hu|hu <;> obtain ⟨p,hp,he⟩ := mem_image.mp hu <;> rw [← he]
    · simpa [role_left w (ht hp),show k ≠ 0 by omega,pin] using leftSp hp
    · simpa [role_right w (ht hp),pin] using rightSp hp
  · change Injective (Sum.elim (Subtype.val : O → V) (Sum.elim pin middle))
    apply Sum.elim_injective.mpr; refine ⟨Subtype.val_injective,Sum.elim_injective.mpr ⟨hpInj,hmInj,?_⟩,?_⟩
    · intro s t he; have eq := congrArg layer he
      have := hpin s; have := hmid t; have := t.2.isLt; omega
    · rintro z (s|t) he
      · have eq : layer z.val = layer (pin s) := congrArg layer he
        have := hold z; have := hpin s; omega
      · have eq : layer z.val = layer (middle t) := congrArg layer he
        have := hold z; have := hmid t; have := t.2.isLt; omega

def windowLoss (k K F : ℕ) := pathLoss k K * roleCost (k+2) * thinCost k F

/-- A routed graph on at most `2D` vertices with at least a constant times
`D^(k+2)/n` distinct edges. -/
theorem extract_window [Nonempty V] {f : ℕ → ℕ} {k K D : ℕ} (hk : 1 ≤ k) (hf : Monotone f)
    (hD : 0 < D) (hd : ∀ x, G.degree x ≤ D)
    (hs : Fintype.card V * D^(k+2) ≤ pathLoss k K * (clean G f k).card) :
    ∃ W : Pattern, Fintype.card W.V ≤ 2*D ∧ Nonempty (Layout W k G) ∧
      D^(k+2) ≤ windowLoss k K (f k) * Fintype.card V * Fintype.card W.E := by
  obtain ⟨w,hw⟩ := select_window G f k
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have he := hs.trans (Nat.mul_le_mul_left (pathLoss k K) hw)
  have hwpos : w.paths.Nonempty := by
    apply card_pos.mp; by_contra! h
    rw [show w.paths.card = 0 by omega,mul_zero,mul_zero] at he
    exact (Nat.mul_pos hn (pow_pos hD _)).not_ge he
  obtain ⟨T,ht,priv,hT⟩ := thin_window w hk hf
  obtain ⟨W,hv,hedge,hL⟩ := shadow_of_private w hwpos hk hd ht priv
  refine ⟨W,hv,hL,Nat.le_of_mul_le_mul_left (c := Fintype.card V) (he.trans ?_) hn⟩
  rw [hedge]
  calc _ ≤ pathLoss k K * ((roleCost (k+2) * Fintype.card V^2) * (thinCost k (f k) * T.card)) := by gcongr
       _ = _ := by unfold windowLoss; ring

end E571.Light
