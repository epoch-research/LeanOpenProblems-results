import Submission.LightFibers
import Submission.LightPacking
import Submission.PortModel

/-! # Disjoint path representatives between two neighborhoods -/
namespace Erdos571.LightModel

open Erdos571.Routes Erdos571.LightFib Erdos571.LightPack Finset Function SimpleGraph

set_option maxHeartbeats 600000 in
/-- Pack a family of light routes, preserving a constant fraction in a common pair of
neighborhoods, as disjoint representatives of the edges of one bipartite graph. -/
theorem extract {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {l Δ B : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) {F : (i : ℕ) → Finset (Route V i)}
    {P : Finset (Route V (l+3))} (hP : ∀ p ∈ P, Valid G p ∧ Light F (l+1) p)
    (hB : ∀ i, 1 ≤ i → i ≤ l+1 → Bounded (F i) B) (hpos : 0 < P.card) :
    ∃ A D : Finset V, ∃ R : A → D → Prop, Nonempty (PortModel G R l) ∧
      A.card + D.card ≤ 2*Δ ∧ P.card ≤ (Fintype.card V)^2 * packingFactor l B (B^2) *
        Nat.card (PortEdge R) := by
  classical
  obtain ⟨x,y,hxy,hcount⟩ := exists_distinct_anchors (fun p hp => (hP p hp).1) hpos
  let Q := fiber P x y
  have valid {p : Route V (l+3)} (hp : p∈Q) := (hP p ((mem_fiber ..).mp hp).1).1
  obtain ⟨S,hS,hcount',hpair,hinner,hLR,hLI,hRI⟩ := exists_packing Q lp rp wp
    (fun _ hp => lp_ne_rp (valid hp)) (fun _ hp => wp_ne_lp (valid hp))
    (fun _ hp => wp_ne_rp (valid hp)) (fun _ hp => wp_injective (valid hp))
    (card_filter_lp_rp hP hB x y) (card_filter_wp hP hB x y)
  let A := S.image lp
  let D := S.image rp
  let I := S.biUnion fun p => univ.image (wp p)
  let f : S → A × D := fun p => (⟨lp p.val, mem_image_of_mem _ p.property⟩,
    ⟨rp p.val, mem_image_of_mem _ p.property⟩)
  have hf : Injective f := by
    intro p q h
    exact Subtype.ext (hpair p.property q.property (congrArg (Prod.map Subtype.val Subtype.val) h))
  let R : A → D → Prop := fun a b => (a,b) ∈ Set.range f
  let e : S ≃ PortEdge R := Equiv.ofInjective f hf
  have he (z : PortEdge R) : f (e.symm z) = z.val := congrArg Subtype.val (e.apply_symm_apply z)
  have size : S.card = Nat.card (PortEdge R) := by simpa [Nat.card_eq_fintype_card] using Fintype.card_congr e
  have side {p : Route V (l+3)} (hp : p∈S) : G.Adj x (lp p) ∧ G.Adj y (rp p) := by
    obtain ⟨_, hx, hy⟩ := (mem_fiber ..).mp (hS hp)
    exact ⟨hx ▸ first_adj_lp (valid (hS hp)), hy ▸ (rp_adj_last (valid (hS hp))).symm⟩
  have leftAdj {v : V} (hv : v∈A) : G.Adj x v := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv; exact (side hp).1
  have rightAdj {v : V} (hv : v∈D) : G.Adj y v := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv; exact (side hp).2
  refine ⟨A,D,R,?_,?_,?_⟩
  · let an : Bool → V := fun b => if b then y else x
    let br : A ⊕ D → V := Sum.elim Subtype.val Subtype.val
    let inn : PortEdge R × Fin l → V := fun p => wp (e.symm p.1).val p.2
    let pt : PortSites R l → V := Sum.elim an (Sum.elim br inn)
    have hi (p : PortEdge R × Fin l) : inn p ∈ I := mem_biUnion.mpr
      ⟨(e.symm p.1).val,(e.symm p.1).property,mem_image_of_mem _ (mem_univ _)⟩
    have hainj : Injective an := by rintro (_|_) (_|_) <;> simp [an, hxy, hxy.symm]
    have hbinj : Injective br := Sum.elim_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective,
      fun a d => disjoint_iff_ne.mp hLR _ a.property _ d.property⟩
    have hiinj : Injective inn := hinner.comp (e.symm.injective.prodMap (g := id) injective_id)
    have h2inj : Injective (Sum.elim br inn) := by
      refine Sum.elim_injective.mpr ⟨hbinj,hiinj,?_⟩
      rintro (a|d) z
      · exact disjoint_iff_ne.mp hLI _ a.property _ (hi z)
      · exact disjoint_iff_ne.mp hRI _ d.property _ (hi z)
    have avoid {p : Route V (l+3)} (hp : p∈S) (i : Fin ((l+3)+1)) (h0 : 0 < i.val) (hl : i.val < l + 3)
        (b : Bool) : an b ≠ p i := by
      obtain ⟨_, hx, hy⟩ := (mem_fiber ..).mp (hS hp)
      cases b
      · change x ≠ p i
        rw [← hx]; exact (valid (hS hp)).1.ne (fun hi => by simp [← hi] at h0)
      · change y ≠ p i
        rw [← hy]; exact (valid (hS hp)).1.ne (fun hi => by simp [← hi] at hl)
    have hpt : Injective pt := by
      apply Sum.elim_injective.mpr; refine ⟨hainj,h2inj,?_⟩
      rintro b ((a|d)|z)
      · obtain ⟨p,hp,ha⟩ := mem_image.mp a.property
        change an b ≠ a.val
        exact ha ▸ avoid hp _ (by change 0 < 1; decide) (by change 1 < l+3; omega) b
      · obtain ⟨p,hp,hd⟩ := mem_image.mp d.property
        change an b ≠ d.val
        exact hd ▸ avoid hp _ (by change 0 < l+2; omega) (by change l+2 < l+3; omega) b
      · exact avoid (e.symm z.1).property _ (by change 0 < z.2.val+2; omega)
          (by change z.2.val+2 < l+3; have := z.2.isLt; omega) b
    refine ⟨⟨⟨pt,hpt⟩,fun a => leftAdj a.property,fun d => rightAdj d.property,?_⟩⟩
    intro z i
    have heq (t : Fin (l+2)) : pt (portRoute l z t) = (e.symm z).val ⟨1+t.val,by have := t.isLt; omega⟩ := by
      refine Fin.cases ?_ (fun j => ?_) t
      · simp only [portRoute, stretched_zero]
        exact (congrArg (fun w : A × D => w.1.val) (he z)).symm
      · refine Fin.lastCases ?_ (fun k => ?_) j
        · change pt (portRoute l z (Fin.last (l+1))) = _
          simp only [portRoute, stretched_last]
          have h := (congrArg (fun w : A × D => w.2.val) (he z)).symm
          change z.val.2.val = (e.symm z).val ⟨1+(l+1),_⟩
          simpa only [f, rp,show 1+(l+1)=l+2 by omega] using h
        · simp only [portRoute, stretched_inner]
          change (e.symm z).val _ = (e.symm z).val _
          apply congrArg; apply Fin.ext
          change k.val+2 = 1+(k.val+1); omega
    change G.Adj (pt (portRoute l z i.castSucc)) (pt (portRoute l z i.succ))
    rw [heq, heq]
    apply (valid (hS (e.symm z).property)).2 ⟨1+i.val, by have := i.isLt; omega⟩
  · have ha : A.card ≤ G.degree x := (card_le_card (t := G.neighborFinset x)
      (fun a ha => (G.mem_neighborFinset x a).mpr (leftAdj ha))).trans_eq (G.card_neighborFinset_eq_degree x)
    have hd : D.card ≤ G.degree y := (card_le_card (t := G.neighborFinset y)
      (fun d hd => (G.mem_neighborFinset y d).mpr (rightAdj hd))).trans_eq (G.card_neighborFinset_eq_degree y)
    exact (Nat.add_le_add (ha.trans (hΔ x)) (hd.trans (hΔ y))).trans_eq (two_mul Δ).symm
  · calc
      P.card ≤ (Fintype.card V)^2 * Q.card := by simpa only [Q,pow_two] using hcount
      _ ≤ (Fintype.card V)^2 * (S.card * packingFactor l B (B^2)) := Nat.mul_le_mul_left _ hcount'
      _ = _ := by rw [size]; ac_rfl

/-- The macroedges really give distinct edges of the ordinary simple graph. -/
theorem card_portEdge_le {A D : Type*} [Fintype A] [Fintype D] (R : A → D → Prop)
    [Fintype (relGraph R).edgeSet] : Nat.card (PortEdge R) ≤ (relGraph R).edgeFinset.card := by
  classical
  let f : PortEdge R → (relGraph R).edgeSet := fun z => ⟨s(.inl z.val.1, .inr z.val.2), z.property⟩
  have hf : Injective f := by
    rintro ⟨⟨a,b⟩, h⟩ ⟨⟨a',b'⟩, h'⟩ he
    have e := congrArg Subtype.val he
    simpa [f,Sym2.eq_iff] using e
  simpa [Nat.card_eq_fintype_card, edgeFinset] using Fintype.card_le_of_injective f hf

end Erdos571.LightModel
