import Submission.BipPair
import Submission.BipOrder

/-! A permutation of directed edges with at most one two-step descent at each vertex. -/
namespace EG184.BipProof
open Finset

abbrev Arrow := ℕ × ℕ

def edgeOf (d : Arrow) : Edge := s(d.1,d.2)

def drops (D : Finset Arrow) (p : Arrow → Arrow) := D.filter (fun d => (p d).2 < d.1)

structure Circuitry (D : Finset Arrow) (p : Arrow → Arrow) : Prop where
  mem : ∀ d ∈ D, p d ∈ D
  inj : (D : Set Arrow).InjOn p
  follow : ∀ d ∈ D, (p d).1 = d.2

/-- Pair consecutive neighbors at every vertex. Reversal and local pairing are two
fixed-point-free involutions on darts. Alternating on both consistently orients the edges;
routing inputs to the next block gives a drop only when wrapping around. -/
theorem orient (E : Edges) (V : Finset ℕ) (hOn : On E V) (he : ∀ v ∈ V, deg E v % 2 = 0) :
    ∃ (D : Finset Arrow) (p : Arrow → Arrow), D.image edgeOf = E ∧
      (∀ d ∈ D, d.swap ∉ D) ∧ Circuitry D p ∧ (drops D p).card ≤ V.card := by
  classical
  let U := (V.product V).filter (fun d => edgeOf d ∈ E)
  have hU (d : Arrow) : d ∈ U ↔ edgeOf d ∈ E := by
    refine ⟨fun h => (mem_filter.mp h).2,fun h => ?_⟩
    have hv := hOn d.1 d.2 h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hv.1,hv.2.1⟩,h⟩
  have hEven {d : Arrow} (hd : d ∈ U) : (nb E d.1).card % 2 = 0 :=
    he d.1 (hOn _ _ ((hU d).mp hd)).1
  have hNb {d : Arrow} (hd : d ∈ U) : d.2 ∈ nb E d.1 := mem_nb.mpr ((hU _).mp hd)
  let m (d : Arrow) : Arrow := (d.1,mate (nb E d.1) d.2)
  have hm : Pairing U m := by
    refine ⟨fun d hd => (hU _).mpr (mem_nb.mp (mate_mem (hEven hd) (hNb hd))),?_,?_⟩
    · rintro ⟨v,w⟩ hd; exact Prod.ext rfl (mate_inv (hEven hd) (hNb hd))
    · intro d hd h; exact mate_ne (hEven hd) (hNb hd) (congrArg Prod.snd h)
  have hr : Pairing U Prod.swap := by
    refine ⟨fun d hd => (hU _).mpr ?_, fun d _ => d.swap_swap, ?_⟩
    · show s(d.2,d.1) ∈ E; rw [Sym2.eq_swap]; exact (hU d).mp hd
    · intro d hd h; exact (hOn _ _ ((hU d).mp hd)).2.2 (congrArg Prod.snd h)
  obtain ⟨c,hc⟩ := alternating U m Prod.swap hm hr
  have hcol (v) : ∀ w ∈ nb E v, c (v,mate (nb E v) w) ↔ ¬c (v,w) :=
    fun w hw => (hc (v,w) ((hU _).mpr (mem_nb.mp hw))).1
  let D := U.filter c
  have hdU {d : Arrow} (hd : d ∈ D) : d ∈ U := (mem_filter.mp hd).1
  have hBack {d : Arrow} (hd : d ∈ D) : ¬ c d.swap :=
    fun h => (hc d (hdU hd)).2.mp h (mem_filter.mp hd).2
  have hNs {d : Arrow} (hd : d ∈ D) : d.1 ∈ nb E d.2 := hNb (hr.mem d (hdU hd))
  have hEs {d : Arrow} (hd : d ∈ D) : (nb E d.2).card % 2 = 0 := hEven (hr.mem d (hdU hd))
  have hchoice (d : Arrow) (hd : d ∈ D) :=
    route (hEs hd) (fun z => c (d.2,z)) (hcol _) (hNs hd)
  choose! f hfm hfc hfb using hchoice
  let p (d : Arrow) : Arrow := (d.2, f d)
  have unique {d e : Arrow} (hd : d ∈ D) (hz : e ∈ D) (hv : d.2 = e.2)
      (hb : block (nb E d.2) d.1 = block (nb E e.2) e.1) : d = e := by
    obtain ⟨x,v⟩ := d; obtain ⟨y,w⟩ := e; change v = w at hv; subst w
    exact Prod.ext (inputs_unique (c := fun t => c (v,t)) (hEs hz) (hcol v) (hNs hz) (hNs hd) (hBack hz) (hBack hd) hb) rfl
  refine ⟨D,p,?_, fun _ hd h => hBack hd (mem_filter.mp h).2, ?_, ?_⟩
  · apply Subset.antisymm
    · intro e h; obtain ⟨d,hd,rfl⟩ := mem_image.mp h; exact (hU _).mp (hdU hd)
    · intro e he'
      induction e using Sym2.inductionOn with | _ x y =>
      have hu : (x,y) ∈ U := (hU _).mpr he'
      by_cases h : c (x,y)
      · exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨hu,h⟩,rfl⟩
      · exact mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨hr.mem _ hu,(hc _ hu).2.mpr h⟩,Sym2.eq_swap⟩
  · refine ⟨fun d hd => mem_filter.mpr ⟨(hU _).mpr (mem_nb.mp (hfm d hd)),hfc d hd⟩,?_,by intros; rfl⟩
    intro d hd e hz h
    have hv : d.2 = e.2 := congrArg Prod.fst h
    have hf : f d = f e := congrArg Prod.snd h
    apply unique hd hz hv
    have h₁ := hfb d hd
    have h₂ := hfb e hz
    rw [hv,hf] at h₁
    rw [hv]
    apply nextBlock_inj _ (block_lt (hEs hz) (hNs hz)) (h₁.symm.trans h₂)
    rw [← hv]; exact block_lt (hEs hd) (hNs hd)
  · apply card_le_card_of_injOn Prod.snd
    · intro d hd
      exact (hOn _ _ ((hU _).mp (hdU (mem_filter.mp hd).1))).2.1
    · intro d hd e hz hv
      obtain ⟨hd, hdl⟩ := mem_filter.mp hd
      obtain ⟨hz, hzl⟩ := mem_filter.mp hz
      apply unique hd hz hv
      have h₁ := last_of_drop (hEs hd) (hNs hd) (hfm _ hd) (hfb _ hd) hdl
      have h₂ := last_of_drop (hEs hz) (hNs hz) (hfm _ hz) (hfb _ hz) hzl
      change d.2 = e.2 at hv; rw [hv] at h₁ ⊢; omega

end EG184.BipProof
