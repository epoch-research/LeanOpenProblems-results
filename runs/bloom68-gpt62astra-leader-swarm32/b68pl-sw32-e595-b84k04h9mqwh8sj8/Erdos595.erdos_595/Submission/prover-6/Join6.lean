import Submission.Cone116
import Submission.Registry
import Submission.StatusGraph
import Submission.Conclude595

namespace Join6
open E595Status
universe u

theorem solved : ∃(V : Type u) (_ : Infinite V) (G : SimpleGraph V),
    G.CliqueFree 4 ∧ ¬ E595Conclude.Cover G := by
  classical
  obtain ⟨L,B,hB⟩ := E595Cone116.exists_cone (ULift.{u} (Set ℕ))
  let A := Slot B
  let Q := L × Center B
  let alt (q : Q) : A := centerSlot q.1 q.2
  let C := Option (ULift.{u} ℕ)
  obtain ⟨I,ord,wf,hreg⟩ := E595Registry.exists_registry A L C Q (pointSlot B) alt
  letI : LinearOrder I := ord
  letI : WellFoundedLT I := wf
  let W := I → Letter B
  let G := graph I B
  suffices hn : ¬ E595Conclude.Cover G from ⟨W,E595Conclude.infinite_of_not_cover hn,G, graph_free _ _,hn⟩
  intro hcover
  obtain ⟨c,csym,hc⟩ := E595Conclude.labeling_of_cover hcover
  let t (w : W) (p : I → A) (d : L) : C := if G.Adj w (row p d) then some (ULift.up (c w (row p d))) else none
  have tier (w : W) (p : I → A) (d : L) (n : ℕ) : t w p d = some (ULift.up n) ↔ G.Adj w (row p d) ∧ c w (row p d)=n := by
    by_cases hy : G.Adj w (row p d)
    · simp only [t, if_pos hy, true_and]
      change some (ULift.up (c w (row p d)) : ULift.{u} ℕ) = some (ULift.up n) ↔ _
      constructor
      · intro h; exact ⟨hy,congrArg ULift.down (Option.some.inj h)⟩
      · intro h; rw [h.2]
    · simp [t,hy]
  let pick (p : I → A) (q : Q) := row p q.1
  obtain ⟨b,M,hm⟩ := hreg W t pick
  let R (d l:L) : Set ℕ := {n | ∃ w ∈ M, t w b d=some (ULift.up n) ∧ t w b l=some (ULift.up n)}
  have hsym (x y : L) : R x y = R y x := by ext n; simp only [R, Set.mem_setOf_eq]; constructor <;> rintro ⟨v,hv,h1,h2⟩ <;> exact ⟨v,hv,h2,h1⟩
  obtain ⟨d,S,palette,hsp,htf,hchrom⟩ := hB (fun a b => ULift.up (R a b)) (fun x y => congrArg ULift.up (hsym x y))
  let q : Q := (d,⟨S,htf⟩)
  obtain ⟨i,x,hprefix,hx,hb,matchx,hw⟩ := hm q
  have hed (l : L) (hl : l ∈ S) : G.Adj (row x d) (row b l) := row_adj i q.2 hx hb hprefix (hsp l hl).1 hl
  let f (l : L) : ℕ := c (row x d) (row b l)
  have hfout (l:L) (hl:l∈S) : f l ∉ R d l := by
    rintro ⟨v,hv,h1,h2⟩
    obtain ⟨hva,e1⟩ := (tier v x d (f l)).mp ((congrFun (matchx v hv) d).trans h1)
    obtain ⟨hvb,e2⟩ := (tier v b l (f l)).mp h2
    exact hc _ _ _ hva hvb (hed l hl) ⟨e1.trans e2.symm, e1⟩
  obtain ⟨l,hl,m,hms,ha,hem,he⟩ := hchrom f
  have ep (j:L) (hj:j∈S) : t (pick x q) b j = some (ULift.up (f j)) := (tier _ _ _ _).mpr ⟨hed j hj,rfl⟩
  obtain ⟨v,hv,ev,ev'⟩ := hw l m _ (ep l hl) ((ep m hms).trans (by rw [he]))
  have hin : f l ∈ R l m := ⟨v,hv,ev,ev'⟩
  exact hfout l hl (by rwa [show R d l = R l m from congrArg ULift.down (((hsp l hl).2).trans hem.symm)])

end Join6
