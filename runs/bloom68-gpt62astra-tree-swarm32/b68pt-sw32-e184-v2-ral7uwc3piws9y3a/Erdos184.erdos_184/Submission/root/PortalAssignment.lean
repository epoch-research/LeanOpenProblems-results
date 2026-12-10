import Submission.DenseIface
import Submission.PortalSelect

/-! Assign an ordinary portal edge, in the requested direction, to every crossing job. -/

namespace EG184
open SimpleGraph
open scoped Classical

/-- Selected oriented terminals for a family of inter-cluster crossing requests. -/
structure JobPortals {J V : Type*} [Fintype J] {k : ℕ} (G : SimpleGraph V)
    (bad : Finset V) (col : V → Fin 5) (cl : V → Fin k) (R : ℕ)
    (t : J → Fin 5) (x y : J → V) where
  left : J → V
  right : J → V
  clLeft : ∀ j, cl (left j) = cl (x j)
  clRight : ∀ j, cl (right j) = cl (y j)
  edge : ∀ j, G.Adj (left j) (right j)
  ordinary : ∀ j, left j ∉ bad ∧ right j ∉ bad
  colors : ∀ j, (col (left j) = t j + 1 ∧ col (right j) = t j + 2) ∨
    (col (left j) = t j + 2 ∧ col (right j) = t j + 1)
  inj : Function.Injective (fun j ↦ s(left j, right j))
  load : ∀ v, Fintype.card {j : J // left j = v ∨ right j = v} ≤ R

private theorem keycolor {a b u v : Fin 5}
    (h : (u = a+1 ∧ v = a+2) ∨ (u = a+2 ∧ v = a+1))
    (h' : (u = b+1 ∧ v = b+2) ∨ (u = b+2 ∧ v = b+1)) : a = b := by decide +revert

/-- Edge-disjoint path witnesses and uniqueness of the cluster pair on each path
allow the independent portal pools to serve all jobs within their load limit. -/
theorem exists_jobPortals {J V : Type*} [Fintype J] [Fintype V] {k R np : ℕ}
    {G : SimpleGraph V} {bad : Finset V} {col : V → Fin 5} {cl : V → Fin k}
    (S : PortalSpace G bad col cl R) (P : PathPack (mainGraph G bad col) np)
    (hsize : np ≤ 12 * Fintype.card V) (job : J → Fin np) (x y : J → V)
    (hc : ∀ j, cl (x j) ≠ cl (y j))
    (hwit : ∀ j, s(x j, y j) ∈ (P.walk (job j)).edgeSet)
    (monoX : ∀ j, col (x j) = col (P.src (job j)))
    (monoY : ∀ j, col (y j) = col (P.src (job j)))
    (nodup : ∀ a b : J, job a = job b →
      s(cl (x a), cl (y a)) = s(cl (x b), cl (y b)) → a = b) :
    Nonempty (JobPortals G bad col cl R (fun j ↦ col (P.src (job j))) x y) := by
  classical
  let lt (j : J) := cl (x j) < cl (y j)
  let lo (j : J) := if lt j then x j else y j
  let hi (j : J) := if lt j then y j else x j
  let t (j : J) := col (P.src (job j))
  let key (j : J) : PortalKey k := (t j, cl (lo j), cl (hi j))
  have ord (j : J) : cl (lo j) < cl (hi j) := by
    by_cases h : lt j
    · simpa only [lo, hi, if_pos h] using (show cl (x j) < cl (y j) from h)
    · simpa [lo,hi,h] using lt_of_le_of_ne (not_lt.mp h) (hc j).symm
  have orig (j : J) : s(lo j,hi j) = s(x j,y j) := by
    by_cases h : lt j <;> simp [lo,hi,h,Sym2.eq_swap]
  have atKey (j : J) : s(cl (x j),cl (y j)) = s((key j).2.1,(key j).2.2) :=
    congrArg (Sym2.map cl) (orig j).symm
  have hpid ⦃a b : J⦄ (hk : key a = key b) (hp : job a = job b) : a = b :=
    nodup a b hp ((atKey a).trans ((congrArg (fun z : PortalKey k ↦ s(z.2.1,z.2.2)) hk).trans (atKey b).symm))
  let w (j : J) := (lo j, hi j)
  have hmono (j : J) : w j ∈ monoPairs G bad col cl (key j) := by
    have hmain : (mainGraph G bad col).Adj (x j) (y j) := (P.walk (job j)).edges_subset_edgeSet (hwit j)
    simp only [monoPairs,Finset.mem_filter,Finset.mem_univ,true_and]
    refine ⟨ord j, rfl, rfl, ?_⟩
    rcases hmain with ⟨had, hx, hy, _⟩
    by_cases h : lt j
    · simpa only [w, lo, hi, key, if_pos h] using And.intro had ⟨hx,hy,monoX j,monoY j⟩
    · simpa only [w, lo, hi, key, if_neg h] using And.intro had.symm ⟨hy,hx,monoY j,monoX j⟩
  have hwi ⦃a b : J⦄ (hk : key a = key b) (he : w a = w b) : a = b := by
    apply hpid hk
    by_contra hd
    have hxy : s(x a,y a) = s(x b,y b) :=
      (orig a).symm.trans ((congrArg (fun z : V × V ↦ s(z.1,z.2)) he).trans (orig b))
    exact Set.disjoint_left.mp (P.disj hd) (hwit a) (hxy ▸ hwit b)
  have unique ⦃a b : PortalKey k⦄ ⦃e : V × V⦄ (ha : e ∈ S.pool a) (hb : e ∈ S.pool b) : a = b := by
    have oa := S.oriented a e ha
    have ob := S.oriented b e hb
    exact Prod.ext (keycolor (S.colors _ _ ha) (S.colors _ _ hb))
      (Prod.ext (oa.2.1.symm.trans ob.2.1) (oa.2.2.symm.trans ob.2.2))
  obtain ⟨g,hg⟩ := Erdos184.Portal.select_portals key S.pool job w (monoPairs G bad col cl)
    hpid hmono hwi (fun k ↦ (min_le_min_right _ hsize).trans (S.enough k)) unique
  let l (j : J) := if lt j then (g j).1 else (g j).2
  let r (j : J) := if lt j then (g j).2 else (g j).1
  have orient (j : J) := S.oriented _ _ (hg j)
  have unordered (j : J) : s(l j,r j) = s((g j).1,(g j).2) := by
    by_cases h : lt j <;> simp [l,r,h,Sym2.eq_swap]
  refine ⟨⟨l,r, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j
    by_cases h : lt j
    · simpa [l,key,lo,h] using (orient j).2.1
    · simpa [l,key,hi,h] using (orient j).2.2
  · intro j
    by_cases h : lt j
    · simpa [r,key,hi,h] using (orient j).2.2
    · simpa [r,key,lo,h] using (orient j).2.1
  · intro j
    by_cases h : lt j
    · simpa [l,r,h] using (S.edge _ _ (hg j)).1
    · simpa [l,r,h] using (S.edge _ _ (hg j)).1.symm
  · intro j
    by_cases h : lt j
    · simpa [l,r,h] using (S.edge _ _ (hg j)).2
    · simpa [l,r,h] using (S.edge _ _ (hg j)).2.symm
  · intro j
    rcases S.colors _ _ (hg j) with q|q <;> by_cases h : lt j
    · exact Or.inl (by simpa [l,r,key,t,h] using q)
    · exact Or.inr (by simpa [l,r,key,t,h] using q.symm)
    · exact Or.inr (by simpa [l,r,key,t,h] using q)
    · exact Or.inl (by simpa [l,r,key,t,h] using q.symm)
  · intro a b he
    rcases Sym2.mk_eq_mk_iff.mp ((unordered a).symm.trans (he.trans (unordered b))) with h|h
    · exact g.injective h
    · have ha : cl (g a).1 < cl (g a).2 := (orient a).2.1 ▸ (orient a).2.2 ▸ (orient a).1
      have hb : cl (g b).1 < cl (g b).2 := (orient b).2.1 ▸ (orient b).2.2 ▸ (orient b).1
      rw [h] at ha
      exact (not_lt_of_ge (le_of_lt hb) ha).elim
  · intro v
    let f (x : {j : J // l j = v ∨ r j = v}) :
        {z : PortalRef S.pool // z.2.1.1 = v ∨ z.2.1.2 = v} :=
      ⟨⟨key x.1, ⟨g x.1, hg _⟩⟩, by
        by_cases h : lt x.1
        · simpa [l,r,h] using x.2
        · simpa [l,r,h] using x.2.symm⟩
    refine (Fintype.card_le_of_injective f ?_).trans (S.incidence v)
    intro a b h
    exact Subtype.ext (g.injective (congrArg (fun z : {z : PortalRef S.pool // _} ↦ z.1.2.1) h))

end EG184
