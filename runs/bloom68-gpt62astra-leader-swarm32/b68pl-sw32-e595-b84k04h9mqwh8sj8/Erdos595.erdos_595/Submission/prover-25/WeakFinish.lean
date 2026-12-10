import Submission.Core
import Submission.Conclude595

/-! Assemble the status reduction using an edge-subgraph version of the cone statement.
Only the monochromatic portion of the induced neighborhood, not its whole graph,
needs to have uncountable chromatic number. -/
namespace E595
universe u v

def WeakCone {L : Type u} {K : Type v} (B : SimpleGraph L) (r : L → L → K) : Prop :=
  ∃ (k : K) (d : L) (S : Set L), B.CliqueFreeOn S 3 ∧
    (∀ x ∈ S, B.Adj d x ∧ r d x = k) ∧
    ∀ f : L → ℕ, ∃ x ∈ S, ∃ y ∈ S, B.Adj x y ∧ r x y = k ∧ f x = f y

theorem finishWeak
    {L : Type u} [Nonempty L] (B : SimpleGraph L)
    (hB : ∀ R : L → L → Set ℕ, SymmColor R → WeakCone B R)
    (hstatus : ∃ (V : Type u) (G : SimpleGraph V), G.CliqueFree 4 ∧
          ∀ c : V → V → ℕ, SymmColor c → Safe G c → ∃ R : L → L → Set ℕ,
            SymmColor R ∧ ∀ d S, Wild B S → (∀ l ∈ S, B.Adj d l) →
              ∃ f : L → ℕ, (∀ l ∈ S, f l ∉ R d l) ∧
                (∀ l ∈ S, ∀ k ∈ S, f l = f k → f l ∈ R l k)) :
    ∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V),
      G.CliqueFree 4 ∧ ¬ E595Conclude.Cover G := by
  classical
  obtain ⟨V,G,hfree,hG⟩ := hstatus
  have hn : ¬ E595Conclude.Cover G := by
    intro hc
    obtain ⟨c,hs,ha⟩ := E595Conclude.labeling_of_cover hc
    obtain ⟨R,hr,hR⟩ := hG c hs (fun x y z hxy hxz hyz e f => ha x y z hxy hxz hyz ⟨e,e.trans f⟩)
    obtain ⟨k,d,S,htf,hsp,hχ⟩ := hB R hr
    have hwild : Wild B S := ⟨htf,fun h => by
      obtain ⟨x,hx,y,hy,a,_,e⟩ := hχ h
      exact ⟨x,hx,y,hy,a,e⟩⟩
    obtain ⟨f,hm,he⟩ := hR d S hwild (fun l hl => (hsp l hl).1)
    obtain ⟨x,hx,y,hy,_,hxy,e⟩ := hχ f
    exact hm x hx (by simpa only [(hsp x hx).2,hxy] using (he x hx y hy e))
  exact ⟨V,E595Conclude.infinite_of_not_cover hn,G,hfree,hn⟩

/-- This input is definitionally `E595Cone116.exists_cone (ULift (Set ℕ))`.
The statement is kept as a parameter to avoid dependencies on the implementation
of the combinatorial cone construction. -/
theorem finishWeak595
    (hcone : ∃ (L : Type u) (B : SimpleGraph L),
      ∀ h : L → L → ULift.{u} (Set ℕ), SymmColor h →
        ∃ (d : L) (S : Set L) (n : ULift.{u} (Set ℕ)),
          (∀ x ∈ S, B.Adj d x ∧ h d x = n) ∧
          (∀ a∈S, ∀ b∈S, ∀ c∈S, B.Adj a b → B.Adj a c → ¬ B.Adj b c) ∧
          (∀ f : L → ℕ, ∃ a∈S, ∃ b∈S, B.Adj a b ∧ h a b=n ∧ f a=f b))
    (hstatus : ∀ {L : Type u} (B : SimpleGraph L) [Nonempty L],
        ∃ (V : Type u) (G : SimpleGraph V), G.CliqueFree 4 ∧
          ∀ c : V → V → ℕ, SymmColor c → Safe G c → ∃ R : L → L → Set ℕ,
            SymmColor R ∧ ∀ d S, Wild B S → (∀ l ∈ S, B.Adj d l) →
              ∃ f : L → ℕ, (∀ l ∈ S, f l ∉ R d l) ∧
                (∀ l ∈ S, ∀ k ∈ S, f l = f k → f l ∈ R l k)) :
    ∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V),
      G.CliqueFree 4 ∧ ¬ E595Conclude.Cover G := by
  classical
  obtain ⟨L, B, hB⟩ := hcone
  haveI : Nonempty L := ⟨(hB (fun _ _ => .up ∅) (fun _ _ => rfl)).choose⟩
  apply finishWeak B _ (hstatus B)
  intro R hR
  obtain ⟨d,S,n,hd,ht,hχ⟩ := hB (fun a b => .up (R a b))
    (fun a b => congrArg ULift.up (hR a b))
  refine ⟨n.down, d, S, ?_, fun a ha => ⟨(hd a ha).1, congrArg ULift.down (hd a ha).2⟩, ?_⟩
  · rintro t hsub h3
    obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := SimpleGraph.is3Clique_iff.mp h3
    exact ht a (hsub (by simp)) b (hsub (by simp)) c (hsub (by simp)) hab hac hbc
  · intro f
    obtain ⟨a,ha,b,hb,hab,hn,he⟩ := hχ f
    exact ⟨a,ha,b,hb,hab,congrArg ULift.down hn,he⟩

end E595
