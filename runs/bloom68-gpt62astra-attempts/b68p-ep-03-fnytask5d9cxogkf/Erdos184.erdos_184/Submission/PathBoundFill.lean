import Submission.PathBoundAug

/-!
# Keeping heads available during edge insertion

Maintain one head at every support vertex, and a second at every vertex incident to an
uninserted edge, with at most one exception `z`. Give `z` priority as the destination
of the next head transfer. The source has two heads, and is the only new exception.
-/

namespace EG.RootedPaths

variable {V : Type*}

private theorem choose_edge (R : Multiset (Sym2 V)) (z : Option V) (hne : R ≠ 0)
    (hs : ∀ v, s(v,v) ∉ R) :
    ∃ u x, s(u,x) ∈ R ∧ u ≠ x ∧ some x ≠ z ∧
      ∀ v w, s(v,w) ∈ R → some v = z → v = u := by
  classical
  have ne {u x : V} (hm : s(u,x) ∈ R) : u ≠ x := by
    rintro rfl
    exact hs u hm
  by_cases hz : ∃ v w, s(v,w) ∈ R ∧ some v = z
  · obtain ⟨u,x,hm,rfl⟩ := hz
    exact ⟨u,x,hm,ne hm,fun h => ne hm (Option.some.inj h).symm,
      fun _ _ _ h => Option.some.inj h⟩
  · obtain ⟨u,x,hm⟩ := Sym2.exists.mp (Multiset.exists_mem_of_ne_zero hne)
    exact ⟨u,x,hm,ne hm,fun h => hz ⟨x,u,Sym2.eq_swap ▸ hm,h⟩,
      fun v w hm h => (hz ⟨v,w,hm,h⟩).elim⟩

variable [DecidableEq V]

/-- Complete a partial decomposition when the family of paths has the indicated head supply.
The number of paths, including trivial paths, stays constant. -/
theorem fill (S : Finset V) (E : Ed V) (hs : Simple E) (hon : On E S)
    (R : Multiset (Sym2 V)) (P : Multiset (Route V)) (z : Option V)
    (cover : edges P + R = E.val)
    (positive : ∀ v ∈ S, 1 ≤ (heads P).count v)
    (reserve : ∀ v w, s(v,w) ∈ R → some v ≠ z → 2 ≤ (heads P).count v) :
    ∃ Q, edges Q = E.val ∧ Q.card = P.card := by
  classical
  induction R using Multiset.strongInductionOn generalizing P z with
  | _ R ih =>
    by_cases he : R = 0
    · exact ⟨P,by simpa [he] using cover,rfl⟩
    have hd : (edges P + R).Nodup := cover ▸ E.nodup
    have part {e : Sym2 V} (h : e ∈ edges P + R) : e ∈ E := by
      change e ∈ E.val
      rwa [← cover]
    have subR {e : Sym2 V} (h : e ∈ R) : e ∈ E := part (Multiset.mem_add.mpr (.inr h))
    obtain ⟨u,x,hm,hux,hxz,priority⟩ := choose_edge R z he (fun v h => hs v (subR h))
    obtain ⟨huS,hxS⟩ := hon u x (subR hm)
    have hx2 := reserve x u (Sym2.eq_swap ▸ hm) hxz
    obtain ⟨Q,hQ,ch⟩ := augment P hux
      (Multiset.disjoint_left.mp (Multiset.disjoint_of_nodup_add hd).symm hm)
      (Multiset.nodup_add.mp hd).1 (Multiset.one_le_count_iff_mem.mp (positive x hxS))
      (fun w hw => Multiset.one_le_count_iff_mem.mp <|
        positive w (hon u w (part (Multiset.mem_add.mpr (.inl hw)))).2)
    have cardQ : Q.card = P.card := by simpa [heads] using congrArg Multiset.card ch
    have cnt (v : V) : (heads Q).count v + (if v = x then 1 else 0) =
        (heads P).count v + (if v = u then 1 else 0) := by
      simpa only [Multiset.count_cons] using congrArg (Multiset.count v) ch
    have posQ (v : V) (hv : v ∈ S) : 1 ≤ (heads Q).count v := by
      have hc := cnt v
      by_cases hvx : v = x
      · subst v
        simp [hux.symm] at hc
        omega
      · have hp := positive v hv
        simp only [if_neg hvx, Nat.add_zero] at hc
        omega
    obtain ⟨T,hT⟩ := Multiset.exists_cons_of_mem hm
    have hcov : edges Q + T = E.val := by
      rw [hQ, Multiset.cons_add, ← Multiset.add_cons, ← hT, cover]
    have resQ (v w : V) (hv : s(v,w) ∈ T) (hn : some v ≠ some x) : 2 ≤ (heads Q).count v := by
      have hvx : v ≠ x := fun h => hn (congrArg some h)
      have hvR : s(v,w) ∈ R := hT ▸ Multiset.mem_cons_of_mem hv
      have hc := cnt v
      by_cases hvu : v = u
      · subst v
        have hp := positive u huS
        simp [hux] at hc
        omega
      · have hp := reserve v w hvR (fun h => hvu (priority v w hvR h))
        simp [hvx,hvu] at hc
        omega
    obtain ⟨F,hF,hcard⟩ := ih T (hT ▸ Multiset.lt_cons_self ..) Q (some x) hcov posQ resQ
    exact ⟨F,hF,hcard.trans cardQ⟩

end EG.RootedPaths
