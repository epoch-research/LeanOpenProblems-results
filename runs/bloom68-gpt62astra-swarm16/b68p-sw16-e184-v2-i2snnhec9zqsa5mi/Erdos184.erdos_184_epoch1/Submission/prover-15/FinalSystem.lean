import Submission.Support

/-! # Vertex-simple permutation orbits give the required cycle pieces -/

open SimpleGraph Equiv.Perm
open scoped Classical
namespace Erdos184.Angles

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem good_of_final (T : Set G.Dart) (ho : ∀ d, d ∈ T ↔ d.symm ∉ T) (s : Equiv.Perm T)
    (hstep : ∀ d, (s d).val.fst = d.val.snd)
    (hsimple : ∀ d e : T, s.SameCycle d e → d.val.fst = e.val.fst → d = e) :
    Reduction.Good G (Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid s))) := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid s)
  let q : T → Q := Quotient.mk _
  let tail (d : T) := d.val.fst
  let hd (d : T) := d.val.snd
  have hq_s (d : T) : q (s d) = q d := Quotient.sound (SameCycle.refl s d).apply_left
  have hq_inv (d : T) : q (s.symm d) = q d := Quotient.sound (SameCycle.refl s d).symm_apply_left
  have hq_pow (d : T) (k : ℕ) : q ((s ^ k) d) = q d := Quotient.sound ((SameCycle.refl s d).pow_left)
  have prev (d : T) : hd (s.symm d) = tail d := by simpa [hd,tail] using (hstep (s.symm d)).symm
  have ei : Function.Injective (fun d : T ↦ d.val.edge) := by
    intro a b hab
    rcases (dart_edge_eq_iff _ _).mp hab with h|h
    · exact Subtype.ext h
    · exact False.elim (((ho b.val).mp b.prop) (h ▸ a.prop))
  let X (C : Q) : G.Subgraph :=
    { verts := {v | ∃ d : T, q d = C ∧ tail d = v}
      Adj := fun u v ↦ ∃ d : T, q d = C ∧ (tail d = u ∧ hd d = v ∨ tail d = v ∧ hd d = u)
      adj_sub := by
        rintro u v ⟨d, _, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
        · exact d.val.adj
        · exact d.val.adj.symm
      edge_vert := by
        rintro u v ⟨d,h,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
        · exact ⟨d,h,rfl⟩
        · exact ⟨s d,(hq_s _).trans h,hstep d⟩
      symm.symm := by
        rintro u v ⟨d,h,h'|h'⟩
        · exact ⟨d,h,Or.inr h'⟩
        · exact ⟨d,h,Or.inl h'⟩ }
  have edges (C : Q) (e : Sym2 V) : e ∈ (X C).edgeSet ↔ ∃ d : T, q d = C ∧ d.val.edge = e := by
    induction e using Sym2.ind with
    | _ a b => simp only [Subgraph.mem_edgeSet, dart_edge_eq_mk'_iff']; rfl
  apply Reduction.Good.of_iUnion X
  · intro C
    rcases Quotient.mk_surjective C with ⟨d,rfl⟩
    let v : ∀ (e : T), q e = q d → (X (q d)).verts := fun e h ↦ ⟨tail e,e,h,rfl⟩
    have reach (k : ℕ) : (X (q d)).coe.Reachable (v d rfl) (v ((s^k) d) (hq_pow d k)) := by
      induction k with
      | zero => exact Reachable.rfl
      | succ k ih =>
        apply ih.trans
        apply SimpleGraph.Adj.reachable
        refine ⟨(s ^ k) d, hq_pow _ _,Or.inl ⟨rfl,?_⟩⟩
        change hd ((s^k) d) = tail ((s^(k+1)) d)
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (hstep _).symm
    left
    constructor
    · have hv (w : (X (q d)).verts) : (X (q d)).coe.Reachable (v d rfl) w := by
        obtain ⟨e,he,he'⟩ := w.prop
        have hh : s.SameCycle d e := Quotient.exact he.symm
        obtain ⟨k, hk⟩ := hh.exists_nat_pow_eq
        have eq : v ((s^k) d) (hq_pow _ _) = w := Subtype.ext (hk ▸ he')
        exact eq ▸ reach k
      have : Nonempty (X (q d)).verts := ⟨v d rfl⟩
      exact ⟨fun a b ↦ (hv a).symm.trans (hv b)⟩
    · intro w
      obtain ⟨e,he,he'⟩ := w.prop
      have inej {a b : T} (ha : q a = q b) (hte : tail a = tail b) : a=b := hsimple _ _ (Quotient.exact ha) hte
      have nbr : (X (q d)).neighborSet (tail e) = {hd e, tail (s.symm e)} := by
        ext z
        constructor
        · rintro ⟨f,hf,⟨hft,hfh⟩|⟨hft,hfh⟩⟩
          · have hh := inej (hf.trans he.symm) hft
            exact Or.inl (hh ▸ hfh.symm)
          · have hh : s f = e := inej ((hq_s f).trans (hf.trans he.symm)) ((hstep f).trans hfh)
            have hf' : s.symm e = f := s.symm_apply_eq.mpr hh.symm
            exact Or.inr (hf' ▸ hft.symm)
        · rintro (h|h)
          · exact ⟨e,he,Or.inl ⟨rfl,h.symm⟩⟩
          · exact ⟨s.symm e,(hq_inv e).trans he,Or.inr ⟨h.symm,prev _⟩⟩
      have ne : hd e ≠ tail (s.symm e) := by
        intro hh
        have same : e.val.edge = (s.symm e).val.edge := by
          apply Sym2.eq_iff.mpr
          exact Or.inr ⟨(prev e).symm,hh⟩
        have eq := ei same
        exact e.val.fst_ne_snd (by simpa only [← eq] using hh.symm)
      rw [Subgraph.coe_degree, ← Subgraph.finset_card_neighborSet_eq_degree, Set.toFinset_card, Set.fintypeCard_eq_ncard]
      rw [← he',nbr, Set.ncard_pair ne]
  · intro C C' hne
    apply Set.disjoint_left.mpr
    intro e h h'
    obtain ⟨a,ha,ha'⟩ := (edges _ _).mp h
    obtain ⟨b,hb,hb'⟩ := (edges _ _).mp h'
    have eq := ei (ha'.trans hb'.symm)
    exact hne (ha.symm.trans (eq ▸ hb))
  · ext e
    rw [Set.mem_iUnion]
    refine ⟨fun ⟨c,hc⟩ ↦ (X c).edgeSet_subset hc,?_⟩
    induction e using Sym2.ind with
    | _ a b =>
      intro h
      let d : G.Dart := ⟨(a,b),h⟩
      by_cases hd : d ∈ T
      · let x : T := ⟨d,hd⟩
        exact ⟨q x,(edges _ _).mpr ⟨x,rfl,rfl⟩⟩
      · have hh : d.symm ∈ T := (ho _).mpr (by simpa only [Dart.symm_symm] using hd)
        let x : T := ⟨d.symm,hh⟩
        exact ⟨q x,(edges _ _).mpr ⟨x,rfl, d.edge_symm⟩⟩

end Erdos184.Angles
