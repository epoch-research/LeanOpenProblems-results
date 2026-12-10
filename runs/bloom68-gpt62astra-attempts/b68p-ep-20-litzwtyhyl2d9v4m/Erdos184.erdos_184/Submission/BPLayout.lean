import Submission.Base

/-! # Low-descent routing of an even graph

At each vertex the sorted incidences form pairs. A Hall transversal selects
one departure per edge and per pair; the complements are the arrivals. Route
each arrival to the departure in the next pair at the same vertex.
-/

namespace EG184.BP
open Function Finset
open scoped Classical
noncomputable section

/-- The two incidences of each edge are in bijection with the two slots of
each block. Select an incidence of every edge, hitting every block once. -/
private theorem transversal {I B : Type*} [Fintype I] [Fintype B]
    (d : I × Bool ≃ B × Bool) :
    ∃ b : I → Bool, Bijective (fun a => (d (a,b a)).1) ∧
      Bijective (fun a => (d (a,!(b a))).1) := by
  classical
  have hc : Fintype.card I = Fintype.card B := by
    have := Fintype.card_congr d
    simp only [Fintype.card_prod, Fintype.card_bool] at this; omega
  let t (a : I) : Finset B := {(d (a,false)).1, (d (a,true)).1}
  have hall (s : Finset I) : s.card ≤ (s.biUnion t).card := by
    have h : (s ×ˢ (univ : Finset Bool)).card ≤ ((s.biUnion t) ×ˢ (univ : Finset Bool)).card := by
      apply card_le_card_of_injOn d _ d.injective.injOn
      rintro ⟨a,b⟩ hab
      refine mem_product.mpr ⟨mem_biUnion.mpr ⟨a, (mem_product.mp hab).1, ?_⟩, mem_univ _⟩
      cases b <;> simp [t]
    simp only [card_product, card_univ, Fintype.card_bool] at h; omega
  obtain ⟨f, hfi, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).1 hall
  have pick (a : I) : ∃ b : Bool, (d (a,b)).1 = f a := by
    rcases mem_insert.mp (hf a) with h | h
    · exact ⟨false, h.symm⟩
    · exact ⟨true, (mem_singleton.mp h).symm⟩
  choose b hb using pick
  have hfb : Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hfi, hc⟩
  refine ⟨b, by simpa only [hb] using hfb, (Fintype.bijective_iff_surjective_and_card _).2 ⟨?_, hc⟩⟩
  intro i
  obtain ⟨a, ha⟩ := hfb.2 i
  obtain ⟨⟨c,z⟩, hc⟩ := d.surjective (i, !(d (a,b a)).2)
  have hz : z ≠ b c := by
    rintro rfl
    have hi := congrArg Prod.fst hc
    change (d (c, b c)).1 = i at hi
    obtain rfl : c = a := hfi ((hb c).symm.trans (hi.trans ha.symm))
    have hbad := congrArg Prod.snd hc
    change (d (c,b c)).2 = !(d (c,b c)).2 at hbad
    exact (Bool.not_eq_self _).mp hbad.symm
  refine ⟨c, ?_⟩
  change (d (c,!(b c))).1 = i
  rw [← Bool.eq_not_of_ne hz]
  exact congrArg Prod.fst hc

/-- Convert a rank to its block and its position in that block. -/
private def slots (m : ℕ) : Fin (m*2) ≃ Fin m × Bool where
  toFun i := (⟨i.val / 2, by have := i.isLt; omega⟩, decide (i.val % 2 = 1))
  invFun p := ⟨p.1.val * 2 + p.2.toNat, by
    rcases p with ⟨i,b⟩; have := i.isLt; cases b <;> simp; omega⟩
  left_inv i := by
    apply Fin.ext
    simp only
    by_cases h : i.val % 2 = 1 <;> simp [h] <;> omega
  right_inv := by
    rintro ⟨i,b⟩; cases b <;> simp [Fin.ext_iff]; omega

variable {V : Type*} [LinearOrder V] {E : Edges V} {K : Finset V}

/-- Edge identifiers, distinguished by writing the smaller endpoint first. -/
abbrev Arc (E : Edges V) := {p : V × V // p.1 < p.2 ∧ s(p.1,p.2) ∈ E}
private abbrev lo (e : Arc E) := e.val.1
private abbrev hi (e : Arc E) := e.val.2
private abbrev edge (e : Arc E) := s(lo e, hi e)
private def ep (e : Arc E) (b : Bool) := if b then hi e else lo e

private theorem edge_inj : Injective (edge (E := E)) := by
  intro e f he
  apply Subtype.ext
  rcases Sym2.eq_iff.mp he with h | h
  · exact Prod.ext h.1 h.2
  · have he : lo e < hi e := e.property.1
    rw [h.1, h.2] at he
    exact (asymm he f.property.1).elim

private theorem edge_present (h : On E K) (z : Sym2 V) :
    z ∈ E → ∃ e : Arc E, edge e = z := by
  refine Sym2.inductionOn z ?_
  intro a b hz
  rcases lt_or_gt_of_ne (h _ _ hz).2.2 with hab | hba
  · exact ⟨⟨(a,b), hab, hz⟩, rfl⟩
  · exact ⟨⟨(b,a), hba, by change s(b,a) ∈ E; rw [Sym2.eq_swap]; exact hz⟩, Sym2.eq_swap⟩

private theorem ep_edge (e : Arc E) (b : Bool) : s(ep e b, ep e (!b)) = edge e := by
  cases b <;> simp [ep, Sym2.eq_swap]

private abbrev Dart (E : Edges V) (K : Finset V) := Σ v : V, ↥(nbr E K v)

private def dart (h : On E K) (x : Arc E × Bool) : Dart E K :=
  ⟨ep x.1 x.2, ep x.1 (!x.2), by
    have he : s(ep x.1 x.2, ep x.1 (!x.2)) ∈ E := by rw [ep_edge]; exact x.1.property.2
    exact mem_filter.mpr ⟨(h _ _ he).2.1, he⟩⟩

private def darts (h : On E K) : Arc E × Bool ≃ Dart E K := Equiv.ofBijective (dart h) (by
  constructor
  · rintro ⟨e,b⟩ ⟨f,c⟩ he
    have h₁ : ep e b = ep f c := congrArg Sigma.fst he
    have h₂ : ep e (!b) = ep f (!c) := congrArg (fun d : Dart E K => d.2.val) he
    have hef := edge_inj (show edge e = edge f by rw [← ep_edge e b, ← ep_edge f c, h₁, h₂])
    subst f
    congr 1
    cases b <;> cases c <;> simp_all [ep, e.property.1.ne, e.property.1.ne']
  · rintro ⟨v,w,hw⟩
    have he := (mem_filter.mp hw).2
    rcases lt_or_gt_of_ne (h _ _ he).2.2 with hvw | hwv
    · exact ⟨(⟨(v,w), hvw, he⟩, false), rfl⟩
    · exact ⟨(⟨(w,v), hwv, by change s(w,v) ∈ E; rwa [Sym2.eq_swap]⟩, true), rfl⟩)

private theorem last_of_not_rise {n} (i : Fin n) (h : ¬ i < finRotate n i) : i.val + 1 = n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have : i = Fin.last n := not_ne_iff.mp (h ∘ (lt_finRotate_iff_ne_last i).2)
    simp [this]

variable [Fintype V]

/-- The initial directed circuit partition, encoded by its successor permutation. -/
theorem ordered_routing (h : On E K) (even : ∀ v, (nbr E K v).card % 2 = 0) :
    ∃ (src dst : Arc E → V) (P : Equiv.Perm (Arc E)),
      Injective (fun a => s(src a, dst a)) ∧
      univ.image (fun a => s(src a, dst a)) = E ∧
      (∀ a, dst a = src (P a)) ∧
      (∑ a, if dst (P a) < src a then 1 else 0) ≤ K.card := by
  classical
  let m (v : V) := (nbr E K v).card / 2
  let B := Σ v : V, Fin (m v)
  have hm (v : V) : Fintype.card ↥(nbr E K v) = m v * 2 := by
    rw [Fintype.card_coe]; have := even v; dsimp [m]; omega
  let rank (v : V) := (Fintype.orderIsoFinOfCardEq ↥(nbr E K v) (hm v)).symm
  let pair : Dart E K ≃ B × Bool :=
    (Equiv.sigmaCongrRight (fun v => (rank v).toEquiv.trans (slots (m v)))).trans
      (Equiv.sigmaProdDistrib (fun v => Fin (m v)) Bool).symm
  let d := (darts h).trans pair
  obtain ⟨b,hdep,harr⟩ := transversal d
  let dep := Equiv.ofBijective _ hdep
  let arr := Equiv.ofBijective _ harr
  let shift : Equiv.Perm B := Equiv.sigmaCongrRight (fun v => finRotate (m v))
  let P := (arr.trans shift).trans dep.symm
  let src (a : Arc E) := ep a (b a)
  let dst (a : Arc E) := ep a (!(b a))
  have hP (a : Arc E) : dep (P a) = shift (arr a) := dep.apply_symm_apply _
  have conn (a : Arc E) : dst a = src (P a) := (congrArg Sigma.fst (hP a)).symm
  have hed (a : Arc E) : s(src a,dst a) = edge a := ep_edge a _
  refine ⟨src,dst,P, ?_, ?_,conn, ?_⟩
  · intro e f hh; exact edge_inj ((hed e).symm.trans (hh.trans (hed f)))
  · ext z
    simp only [mem_image, mem_univ, true_and, hed]
    exact ⟨by rintro ⟨a,rfl⟩; exact a.property.2, edge_present h z⟩
  · have rise (x y : Dart E K) (hs : (pair y).1 = shift (pair x).1)
        (hr : (pair x).1.2 < finRotate _ (pair x).1.2) : x.2.val < y.2.val := by
      rcases x with ⟨v,w⟩
      rcases y with ⟨v',w'⟩
      have hv : v' = v := congrArg Sigma.fst hs
      subst v'
      have hj := eq_of_heq (Sigma.mk.inj_iff.mp hs).2
      have hlt : ((slots (m v)) (rank v w)).1 < ((slots (m v)) (rank v w')).1 := hr.trans_eq hj.symm
      apply (rank v).lt_iff_lt.mp
      change (rank v w).val < (rank v w').val
      change (rank v w).val / 2 < (rank v w').val / 2 at hlt
      omega
    have last (a : Arc E) (ha : dst (P a) < src a) : (arr a).2.val + 1 = m (arr a).1 := by
      apply last_of_not_rise
      intro hr
      have hh := rise (dart h (a, !(b a))) (dart h (P a, b (P a))) (hP a) hr
      change ep a (!(!(b a))) < dst (P a) at hh
      exact ha.not_gt (by simpa [src] using hh)
    rw [← card_filter]
    apply card_le_card_of_injOn dst
    · intro a _; exact (h (src a) (dst a) (by rw [hed]; exact a.property.2)).2.1
    · intro e he f hf hh
      have hl := last e (mem_filter.mp he).2
      have hr := last f (mem_filter.mp hf).2
      apply arr.injective
      have hv : (arr e).1 = (arr f).1 := hh
      generalize arr e = u at hl hv ⊢
      generalize arr f = v at hr hv ⊢
      rcases u with ⟨i,j⟩; rcases v with ⟨i',j'⟩
      dsimp only at hv; subst i'
      exact congrArg (Sigma.mk i) (Fin.ext (by dsimp only at hl hr; omega))

end
end EG184.BP
