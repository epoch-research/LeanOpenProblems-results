import Submission.Core
import Submission.Coloring

/-! # Extracting the physical triangle from a full sequence of role data -/

universe u
namespace Erdos595.Fusion
open Erdos595.Sizes

variable {A I K : Type u} [LinearOrder A] [LinearOrder I]

/-- Two composable tags share an entire color table on the master built from the
frozen injections. A monochromatic triangle in that table yields an actual
monochromatic triangle, using transport to place one of its sites in the right block. -/
theorem final_contra (H : Host A K (Site A I K)) (c : H.V → H.V → ℕ)
    (hc : SafeColor H.G c)
    (d : A → Data A I K H.V)
    (hd : ∀ a, Good H c a (fun b _ => d b) (d a))
    (shift : ∀ f : Tag I → (A → A → ℕ), ∃ t s : Tag I, t.tgt = s.src ∧ f t = f s)
    (ramsey : ∀ q : A → A → ℕ, ∃ a b c : A, a < b ∧ b < c ∧
      q c b = q b a ∧ q b a = q c a) : False := by
  let m : Master A I K := fun a => (d a).e
  have hm (a : A) : Past (a := a) (fun b _ => d b) m := fun _ _ => rfl
  let q (t : Tag I) (a b : A) : ℕ := (d a).row m t b
  obtain ⟨t,s,hts,hq⟩ := shift q
  obtain ⟨g,b,a,hgb,hba,hab,hag⟩ := ramsey (q t)
  obtain ⟨m', hprev, hblock, hrow⟩ := (hd a).move m (hm a) rfl t b s.src
  have heq : m' b t.tgt = m b s.src := by rw [hprev b hba, hts]
  have hga := lt_trans hgb hba
  let x := (d a).w ((d a).e s.src)
  let y := (d b).x (m',t)
  let z := (d g).x (m,s)
  have hxy : H.G.Adj x y := by simpa only [x,y,← hblock] using (hd a).testAdj b hba m' t hprev
  have hxz : H.G.Adj x z := (hd a).testAdj g hga m s (hm a)
  have hyz : H.G.Adj y z := ((hd b).cross g hgb m' t m s (hm b)).2 heq
  have hcxy : c x y = q t a b := by
    calc c x y = (d a).row m' t b := by
           simpa only [x,y,← hblock] using (hd a).testColor b hba m' t hprev
         _ = _ := hrow
  have hcxz : c x z = q s a g := (hd a).testColor g hga m s (hm a)
  have hcyz : c y z = q s b g := (hd b).color g hgb m' t m s (hm b) heq
  rw [← hq] at hcxz hcyz
  exact hc.2 x y z hxy hxz hyz (hcxy.trans ((hab.trans hag).trans hcxz.symm))
    (hcxz.trans (hag.symm.trans hcyz.symm))

end Erdos595.Fusion
