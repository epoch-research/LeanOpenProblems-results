import Submission.ToursOrientation
import Submission.ToursLayout

/-! # The permutation of directed edges obtained by rotating the pairs -/

namespace EG.Tours

variable {V : Type*} {U : Finset V} {E : ES V}

private def reverseArc (d : Arc E) : Arc E :=
  ⟨d.val.swap, Sym2.eq_swap ▸ d.property⟩

private def arcEdge (d : Arc E) : ↥E := ⟨s(d.val.1, d.val.2), d.property⟩

private theorem edge_reverseArc (d : Arc E) : arcEdge (reverseArc d) = arcEdge d :=
  Subtype.ext Sym2.eq_swap

private theorem edge_surj : Function.Surjective (arcEdge (E := E)) := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ a b => exact ⟨⟨(a,b), he⟩, rfl⟩

/-- Orient the darts using the two matchings, then forget their slots to get
an indexing of the original (unordered) edge set. -/
private theorem orient_arcs {I : Type*} [Finite I] (hG : Good U E) (f : I × Bool ≃ Arc E) :
    ∃ (out : I → Bool) (arrive : Equiv.Perm I) (edges : I ≃ ↥E),
      (∀ i, (f (arrive i, !out (arrive i))).val = (f (i, out i)).val.swap) ∧
      ∀ i, (edges i).val = s((f (i,out i)).val.1, (f (i,out i)).val.2) := by
  classical
  let r (d : I × Bool) := f.symm (reverseArc (f d))
  have hr : Function.Involutive r := by
    intro d
    simp only [r, Equiv.apply_symm_apply]
    exact f.symm_apply_apply d
  have hn (d : I × Bool) : r d ≠ d := by
    intro h
    have h' : reverseArc (f d) = f d := f.symm_apply_eq.mp h
    exact (hG _ _ (f d).property).1 (congrArg (fun a : Arc E => a.val.2) h')
  obtain ⟨out, arrive, hr'⟩ := orient_pairs r hr hn
  have ha (i : I) : f (arrive i, !out (arrive i)) = reverseArc (f (i, out i)) :=
    (f.symm_apply_eq.mp (hr' i)).symm
  let sel (i : I) := arcEdge (f (i, out i))
  have hinj : Function.Injective sel := by
    intro i j h
    rcases Sym2.mk_eq_mk_iff.mp (congrArg Subtype.val h) with heq | heq
    · exact congrArg Prod.fst (f.injective (Subtype.ext heq))
    · have hd : f (i, out i) = reverseArc (f (j, out j)) := Subtype.ext heq
      have hp := f.injective (hd.trans (ha j).symm)
      have h1 : i = arrive j := congrArg Prod.fst hp
      have h2 : out i = !out (arrive j) := congrArg Prod.snd hp
      rw [h1] at h2
      exact False.elim ((Bool.not_ne_self _) h2.symm)
  have hsurj : Function.Surjective sel := by
    intro e
    obtain ⟨d, rfl⟩ := edge_surj e
    obtain ⟨⟨i,b⟩, rfl⟩ := f.surjective d
    by_cases hb : b = out i
    · exact ⟨i, hb ▸ rfl⟩
    · obtain ⟨j, rfl⟩ := arrive.surjective i
      rw [Bool.eq_not_of_ne hb, ha, edge_reverseArc]
      exact ⟨j, rfl⟩
  exact ⟨out, arrive, Equiv.ofBijective sel ⟨hinj, hsurj⟩,
    fun i => congrArg Subtype.val (ha i), fun _ => rfl⟩

private theorem rise_unless_last {n : ℕ} (i : Fin n) (hi : i.val + 1 ≠ n) :
    i < finRotate n i := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    apply (lt_finRotate_iff_ne_last i).mpr
    rintro rfl
    exact hi rfl

private theorem port_ext {k : U → ℕ} {a b : Port k} (h : a.1 = b.1) (hi : a.2.val = b.2.val) :
    a = b := by
  obtain ⟨v,i⟩ := a
  obtain ⟨w,j⟩ := b
  change v = w at h
  subst w
  exact congrArg (Sigma.mk v) (Fin.ext hi)

variable [LinearOrder V]

/-- A permutation of directed edges, indexed by their source pairs. Its
successive source labels read off the edges, and after two steps fewer than
or equal to `U.card` labels have decreased. -/
theorem transition_system (hG : Good U E) (heven : ∀ v, Even (deg E v)) :
    ∃ (k : U → ℕ) (p : Equiv.Perm (Port k)) (edges : Port k ≃ ↥E),
      (∀ i, (edges i).val = s(i.1.val, (p i).1.val)) ∧
      (Finset.univ.filter (fun i : Port k => (p (p i)).1.val < i.1.val)).card ≤ U.card := by
  classical
  obtain ⟨k, f, hf, hsort⟩ := sorted_ports hG heven
  obtain ⟨out, arrive, edges, ha, he⟩ := orient_arcs hG f
  let p := arrive.trans (Equiv.sigmaCongrRight fun v => finRotate (k v))
  have head_eq (i : Port k) : (p i).1.val = (f (i, out i)).val.2 :=
    (hf (arrive i) _).symm.trans (congrArg Prod.fst (ha i))
  have tail_eq (i : Port k) : (f (arrive i, !out (arrive i))).val.2 = i.1.val :=
    (congrArg Prod.snd (ha i)).trans (hf i _)
  refine ⟨k, p, edges, fun i => by rw [he, hf, head_eq], ?_⟩
  -- A descent must arrive at the last pair in its vertex's ordering.
  have last_pair (i : Port k) (hi : (p (p i)).1.val < i.1.val) :
      (arrive i).2.val + 1 = k (arrive i).1 := by
    by_contra hn
    have hlt := hsort _ _ _ (rise_unless_last (arrive i).2 hn) (!out (arrive i)) (out (p i))
    change (f (arrive i, !out (arrive i))).val.2 < (f (p i, out (p i))).val.2 at hlt
    rw [tail_eq, ← head_eq] at hlt
    exact (lt_asymm hi hlt)
  -- The arrival vertex therefore identifies the descending edge uniquely.
  apply Finset.card_le_card_of_injOn (fun i => (arrive i).1.val)
  · intro i _; exact (arrive i).1.property
  · intro i hi j hj h
    apply arrive.injective
    have hv : (arrive i).1 = (arrive j).1 := Subtype.ext h
    have h1 := last_pair i (Finset.mem_filter.mp hi).2
    have h2 := last_pair j (Finset.mem_filter.mp hj).2
    apply port_ext hv
    exact Nat.add_right_cancel (h1.trans ((congrArg k hv).trans h2.symm))

end EG.Tours
