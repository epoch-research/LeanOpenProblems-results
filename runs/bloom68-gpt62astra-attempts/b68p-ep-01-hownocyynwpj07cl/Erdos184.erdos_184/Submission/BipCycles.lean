import Submission.BipDrops
import Submission.BipSegment

/-! Extract a simple cycle, switching its last transition with the one entering its start.
The switch costs at most one new descent, but the extracted cycle takes at least two. -/
namespace EG184.BipProof
open Finset

lemma edgeOf_inj {D : Finset Arrow} (hr : ∀ d ∈ D, d.swap ∉ D) : (D : Set Arrow).InjOn edgeOf := by
  intro x hx y hy he
  rcases Sym2.mk_eq_mk_iff.mp he with h|h
  · exact h
  · exact (hr _ hy (h ▸ hx)).elim

theorem decompose (D : Finset Arrow) (p : Arrow → Arrow) (hp : Circuitry D p)
    (hr : ∀ d ∈ D, d.swap ∉ D) (S : Finset ℕ) (hcut : ∀ d ∈ D, d.1 ∈ S ↔ d.2 ∉ S) :
    Sol (D.image edgeOf) (drops D p).card := by
  classical
  by_cases hn : D.Nonempty
  · obtain ⟨L⟩ := segment hp hn hr
    obtain ⟨w,hw,hwa⟩ := hp.onto (L.sub L.mem_start)
    let q := switched p L.stop w
    have he : L.stop.2 = w.2 := L.close.trans ((congrArg Prod.fst hwa).symm.trans (hp.follow w hw))
    have hq : Circuitry D q := switched_circuit hp (L.sub L.mem_stop) hw he
    have hcl (d) (hd : d ∈ L.C) : q d ∈ L.C := by
      by_cases h : d = L.stop
      · subst d; simpa [q,switched,hwa] using L.mem_start
      have hh := L.inside _ hd h
      have hw' : d ≠ w := fun h' => hh.2 (h' ▸ hwa)
      simpa only [q, switched, Equiv.swap_apply_of_ne_of_ne h hw'] using hh.1
    let R := D \ L.C
    obtain ⟨hc, hR⟩ := hq.restrict_diff L.sub hcl
    have hj : Disjoint L.C R := disjoint_sdiff
    have hun : L.C ∪ R = D := union_sdiff_of_subset L.sub
    have hrR (d) (hd : d ∈ R) (hb : d.swap ∈ R) : False := hr d (sdiff_subset hd) (sdiff_subset hb)
    have hrC (d) (hd : d ∈ L.C) (hb : d.swap ∈ L.C) : False := hr d (L.sub hd) (L.sub hb)
    have hcount := two_drops hc ⟨_,L.mem_start⟩ hrC S (fun d hd => hcut d (L.sub hd))
    have hcost : (drops D q).card ≤ (drops D p).card + 1 := switched_cost ..
    have hsplit : (drops L.C q).card + (drops R q).card = (drops D q).card := by
      unfold drops
      rw [← card_union_of_disjoint (hj.mono (filter_subset ..) (filter_subset ..)),← filter_union,hun]
    have solR := decompose R q hR hrR S (fun d hd => hcut d (sdiff_subset hd))
    have solC : Sol (L.C.image edgeOf) 1 := L.edges ▸ Sol.cycle _ L.simple L.length
    have hdj : Disjoint (L.C.image edgeOf) (R.image edgeOf) := by
      apply disjoint_left.mpr
      intro e h₁ h₂
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h₁
      obtain ⟨y,hy,he⟩ := mem_image.mp h₂
      have hh := edgeOf_inj hr (sdiff_subset hy) (L.sub hx) he
      exact (mem_sdiff.mp hy).2 (hh ▸ hx)
    refine Sol.mono (a := 1+(drops R q).card) (by omega) ?_
    simpa only [← image_union,hun] using Sol.join hdj solC solR
  · obtain rfl := not_nonempty_iff_eq_empty.mp hn
    simpa [drops] using Sol.empty
termination_by D.card
decreasing_by
  have := card_sdiff_add_card_eq_card L.sub
  have := card_pos.mpr (show L.C.Nonempty from ⟨_,L.mem_start⟩)
  omega

end EG184.BipProof
