import Submission.RouterPieces
import Submission.RouteAPI

/-! # Local routing tables from bounded independence -/

namespace Erdos184.Router
open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A surviving terminal in class `i` can connect to every one of `r` disjoint, reserved
connected sets in that class. -/
structure Layout (J : SimpleGraph V) (s : Finset V) (k r : ℕ) where
  live : Finset V
  live_sub : live ⊆ s
  loss : (s \ live).card ≤ 4*r*k^2
  label : V → Fin k
  centers : Fin k → Fin r → Finset V
  tiny (i c) : (centers i c).card ≤ 2*k
  conn (i c) : RegionConnected J (centers i c)
  apart (i) : Pairwise (fun c c' => Disjoint (centers i c) (centers i c'))
  reserve (i c) : Disjoint (centers i c) live
  hit (x) (hx : x ∈ live) (c) : ∃ y ∈ centers (label x) c, J.Adj x y

private lemma local_reserve (J : SimpleGraph V) {h k r : ℕ} (p : Finset V)
    (hp : Robust J p h) (hi : IndepBound J p k) (hh : h = r*(2*k)) (hk : 0 < k) :
    ∃ a ⊆ p, ∃ d : Fin r → Finset V, (p\a).card ≤ h ∧
      (∀ c, d c ⊆ p ∧ Disjoint (d c) a ∧ (d c).card ≤ 2*k ∧ RegionConnected J (d c)) ∧
      Pairwise (fun c c' => Disjoint (d c) (d c')) ∧
      (∀ x ∈ a, ∀ c, ∃ y ∈ d c, J.Adj x y) := by
  classical
  subst h
  by_cases hlt : r*(2*k) ≤ p.card
  · obtain ⟨D,hD,hpd,hS⟩ := pack_dominating_sets J p hp hi r le_rfl hlt hk
    let f : Fin r ≃ D := (Finset.equivFinOfCardEq hD).symm
    let z := D.biUnion id
    have hz : z.card ≤ r*(2*k) := by
      simpa [z,hD] using Finset.card_biUnion_le_card_mul D id (2*k) (fun i hi => (hS i hi).2.2.1)
    have hd (c : Fin r) : (f c).val ⊆ z := fun x hx => Finset.mem_biUnion.mpr ⟨_,(f c).property,hx⟩
    refine ⟨p\z, Finset.sdiff_subset, fun c => (f c).val, ?_, ?_, ?_, ?_⟩
    · exact (Finset.card_le_card (show p \ (p\z) ⊆ z by intro x hx; simp_all)).trans hz
    · intro c
      obtain ⟨h₁, -, h₂,h₃, -⟩ := hS _ (f c).2
      exact ⟨h₁, Finset.disjoint_left.mpr fun _ hx hnx => (Finset.mem_sdiff.mp hnx).2 (hd _ hx),h₂,h₃⟩
    · intro c c' hne
      exact hpd (f c).2 (f c').2 (fun he => hne (f.injective (Subtype.ext he)))
    · intro x hx c
      rcases (hS _ (f c).2).2.2.2.2 x hx with hxc | ⟨y,hy,h⟩
      · exact False.elim ((Finset.mem_sdiff.mp hx).2 (hd _ hxc))
      · exact ⟨y,hy,h.symm⟩
  · exact ⟨∅, by simp, fun _ => ∅, by simp; omega, by simp [RegionConnected, Preconnected],
      by simp [Pairwise], by simp⟩

/-- Construct a uniform arrangement of short local routes with an explicit loss bound. -/
noncomputable def buildLayout (J : SimpleGraph V) (s : Finset V) {k : ℕ} (r : ℕ)
    (hs : s.Nonempty) (hi : IndepBound J s k) (hk : 0 < k) : Layout J s k r := by
  classical
  apply Classical.choice
  let h := r*(2*k)
  obtain ⟨P,hP,hrob,hbudget⟩ := exists_robust_regions J s h hs
  have hkP := hP.card_le hi
  choose a hpa d budget hds hdD hit using fun p : ↥P =>
    local_reserve J p.1 (hrob p.val p.property) (hi.mono (hP.inside _ p.2)) (show h=r*(2*k) from rfl) hk
  let live := Finset.univ.biUnion a
  have owner : ∀ x ∈ live, ∃ p : P, x ∈ a p := by simp [live]
  let enc := (Finset.equivFin P).toEmbedding.trans (Fin.castLEEmb hkP)
  let label (x : V) : Fin k := if hx : x ∈ live then enc (owner x hx).choose else ⟨0,hk⟩
  let centers (i : Fin k) (c : Fin r) : Finset V :=
    if hp : ∃ p : P, enc p = i then d hp.choose c else ∅
  have hc (p : P) (c : Fin r) : centers (enc p) c = d p c := by
    have he : ∃ p' : P, enc p' = enc p := ⟨p,rfl⟩
    simp only [centers, dif_pos he, enc.injective he.choose_spec]
  have hapart (p q : P) (hpq : p ≠ q) : Disjoint p.1 q.1 :=
    (hP.apart p.2 q.2 (fun he => hpq (Subtype.ext he))).disjoint
  have hres (p : P) (c : Fin r) : Disjoint (d p c) live := by
    apply Finset.disjoint_left.mpr
    intro x hx hl
    rcases owner x hl with ⟨q,hq⟩
    by_cases he : p = q
    · subst q; exact Finset.disjoint_left.mp (hds p c).2.1 hx hq
    · exact Finset.disjoint_left.mp (hapart p q he) ((hds p c).1 hx) (hpa q hq)
  refine ⟨{ live := live
            label := label
            centers := centers
            live_sub := ?_
            loss := ?_
            tiny := ?_
            conn := ?_
            apart := ?_
            reserve := ?_
            hit := ?_ }⟩
  · intro x hx; obtain ⟨p,hp⟩ := owner x hx; exact hP.inside _ p.2 (hpa _ hp)
  · let miss := Finset.univ.biUnion fun p : P => p.val \ a p
    have hm : miss.card ≤ P.card*h := by
      simpa [miss] using Finset.card_biUnion_le_card_mul (Finset.univ : Finset P) (fun p => p.val \ a p) h (fun p _ => budget p)
    have hh : s \ live ⊆ (s \ P.biUnion id) ∪ miss := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hsx,hlx⟩
      by_cases hxp : x ∈ P.biUnion id
      · obtain ⟨p,hp,hx⟩ := Finset.mem_biUnion.mp hxp
        exact Finset.mem_union_right _ <| Finset.mem_biUnion.mpr ⟨⟨p,hp⟩,Finset.mem_univ _,
          Finset.mem_sdiff.mpr ⟨hx, fun ha => hlx (Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,ha⟩)⟩⟩
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hsx,hxp⟩)
    have hle := (Finset.card_le_card hh).trans (Finset.card_union_le ..)
    have hPk := Nat.mul_le_mul_left h hkP
    dsimp [h] at *
    nlinarith
  · intro i c
    by_cases ex : ∃ p : P, enc p = i
    · obtain ⟨p,rfl⟩ := ex; rw [hc]; exact (hds p c).2.2.1
    · simp only [centers,dif_neg ex]; simp
  · intro i c
    by_cases ex : ∃ p : P, enc p = i
    · obtain ⟨p,rfl⟩ := ex; rw [hc]; exact (hds p c).2.2.2
    · simp [centers,ex,RegionConnected,Preconnected]
  · intro i c c' hne
    by_cases ex : ∃ p : P, enc p = i
    · obtain ⟨p,rfl⟩ := ex; rw [hc,hc]; exact hdD p hne
    · simp only [centers,dif_neg ex]; simp
  · intro i c
    by_cases ex : ∃ p : P, enc p = i
    · obtain ⟨p,rfl⟩ := ex; rw [hc]; exact hres _ _
    · simp only [centers,dif_neg ex]; simp
  · intro x hx c
    simpa only [label, dif_pos hx, hc] using hit _ x (owner x hx).choose_spec c

private lemma avoid_some_set {I : Type*} [Fintype I] (D : I → Finset V) (bad : Finset V)
    (hD : Pairwise (fun c c' => Disjoint (D c) (D c'))) (h : bad.card < Fintype.card I) :
    ∃ c, Disjoint (D c) bad := by
  classical
  by_contra! hall
  have hx : ∀ c, ∃ v : ↥bad, v.val ∈ D c := by
    intro c
    obtain ⟨v,hv,hvb⟩ := Finset.not_disjoint_iff.mp (hall c)
    exact ⟨⟨v,hvb⟩,hv⟩
  choose f hf using hx
  have inj : Function.Injective f := by
    intro i j he
    by_contra ne
    exact Finset.disjoint_left.mp (hD ne) (hf i) (he ▸ hf j)
  have := Fintype.card_le_of_injective f inj
  simp at this
  omega

private lemma transfer_walk {J H : SimpleGraph V} {s : Finset V} {x y : ↥(s : Set V)}
    (p : (J.induce (s:Set V)).Walk x y) (ell : ℕ)
    (hop : ∀ a ∈ s, ∀ b ∈ s, J.Adj a b → ReachIn H ell a b) :
    ReachIn H (ell*p.length) x.val y.val := by
  induction p with
  | nil => exact ReachIn.refl _ _
  | @cons a b c e p ih =>
    simpa [Nat.mul_add, Nat.add_comm] using (hop _ a.2 _ b.2 e).add ih

/-- A single-demand local route against forbidden vertices and edges. -/
lemma Layout.within {J H : SimpleGraph V} {s : Finset V} {k r : ℕ} (R : Layout J s k r)
    {bad : Finset V} (hb : bad.card < r) {x y : V} (hx : x ∈ R.live) (hy : y ∈ R.live)
    (he : R.label x = R.label y) (hxb : x ∉ bad) (hyb : y ∉ bad)
    (hop : ∀ a b, a ∉ bad → b ∉ bad → (a ∉ R.live ∨ a = x ∨ a = y) →
      (b ∉ R.live ∨ b = x ∨ b = y) → J.Adj a b → ReachIn H 2 a b) :
    ReachIn H (4*k+2) x y := by
  classical
  obtain ⟨i, hi⟩ := avoid_some_set (R.centers (R.label x)) bad (R.apart _) (by simpa using hb)
  let d := R.centers (R.label x) i
  have gn {a : V} (ha : a ∈ d) : a ∉ bad := Finset.disjoint_left.mp hi ha
  have gl {a : V} (ha : a ∈ d) : a ∉ R.live := Finset.disjoint_left.mp (R.reserve _ _) ha
  obtain ⟨u,hu,eu⟩ := R.hit _ hx i
  obtain ⟨v,hv,ev⟩ := R.hit _ hy i
  rw [← he] at hv
  let d' := J.induce (d : Set V)
  have conn : RegionConnected J d := R.conn _ _
  obtain ⟨p,hp⟩ := (conn ⟨u,hu⟩ ⟨v,hv⟩).exists_isPath
  have hbound := hp.length_lt
  have heq : Fintype.card ↥(d:Set V) = d.card := (Fintype.card_congr (Equiv.refl ↥d)).trans (Fintype.card_coe d)
  rw [heq] at hbound
  have hmid := transfer_walk p 2 (fun a ha b hbb e => hop _ _ (gn ha) (gn hbb) (.inl (gl ha)) (.inl (gl hbb)) e)
  have hu' := hop _ _ hxb (gn hu) (Or.inr (Or.inl rfl)) (Or.inl (gl hu)) eu
  have hv' := hop _ _ (gn hv) hyb (Or.inl (gl hv)) (Or.inr (Or.inr rfl)) ev.symm
  exact ((hu'.add hmid).add hv').mono (by have ht : d.card ≤ 2*k := R.tiny _ _; omega)

/-- A common neighbor surviving the sample loss, bad vertices and used incident edges
allows one lifted codegree step in `routeGraph`. -/
lemma codegree_hop {G F : SimpleGraph V} {A B : Finset V} {u v x y : V} {cap : ℕ}
    (hop : B.card + 2*cap < ((G.neighborFinset x ∩ G.neighborFinset y) \ A).card)
    (hf : ∀ a ∉ B, F.degree a ≤ cap) (hx : x ∉ B) (hy : y ∉ B)
    (hx' : x ∉ A ∨ x = u ∨ x = v) (hy' : y ∉ A ∨ y = u ∨ y = v) :
    ReachIn (routeGraph G A F B u v) 2 x y := by
  classical
  let N := (G.neighborFinset x ∩ G.neighborFinset y) \ A
  let N' := (B ∪ F.neighborFinset x) ∪ F.neighborFinset y
  have hc : N'.card ≤ B.card + 2*cap := by
    have h := Finset.card_union_le (B∪F.neighborFinset x) (F.neighborFinset y)
    have h' := Finset.card_union_le B (F.neighborFinset x)
    rw [card_neighborFinset_eq_degree] at h
    rw [card_neighborFinset_eq_degree] at h'
    have := hf x hx; have := hf y hy
    dsimp only [N']; omega
  have hn : ¬ N ⊆ N' := fun ss => Nat.not_lt_of_le (Finset.card_le_card ss) (lt_of_le_of_lt hc hop)
  obtain ⟨z,hz,hnz⟩ := Finset.not_subset.mp hn
  rcases Finset.mem_sdiff.mp hz with ⟨hz',hza⟩
  rcases Finset.mem_inter.mp hz' with ⟨hxz,hyz⟩
  have hnz' : z ∉ B ∧ ¬ F.Adj x z ∧ ¬ F.Adj y z := by simpa [N', not_or] using hnz
  have e : (routeGraph G A F B u v).Adj x z :=
    ⟨(G.mem_neighborFinset ..).mp hxz,hnz'.2.1,Or.inr hza,hx,hnz'.1,hx',Or.inl hza⟩
  have e' : (routeGraph G A F B u v).Adj y z :=
    ⟨(G.mem_neighborFinset ..).mp hyz,hnz'.2.2,Or.inr hza,hy,hnz'.1,hy',Or.inl hza⟩
  exact (ReachIn.of_adj e).add (ReachIn.of_adj e'.symm)

/-- The codegree step and the CDS table give the local part of the single-demand oracle. -/
lemma Layout.route_within {G F : SimpleGraph V} {A B s : Finset V} {u v x y : V}
    {k r D t cap : ℕ} (R : Layout (codegreeGraph (fun v => G.neighborFinset v) D) s k r)
    (hA : A ⊆ R.live) (hb : B.card < r)
    (quota : ∀ x y, (G.neighborFinset x ∩ G.neighborFinset y).card ≤
      2*((G.neighborFinset x ∩ G.neighborFinset y) \ A).card + 2*t)
    (hq : 2*(B.card+2*cap) + 2*t < D)
    (hf : ∀ a ∉ B, F.degree a ≤ cap) (hx : x ∈ R.live) (hy : y ∈ R.live)
    (he : R.label x = R.label y) (hxb : x ∉ B) (hyb : y ∉ B)
    (hxa : x ∉ A ∨ x = u ∨ x = v) (hya : y ∉ A ∨ y = u ∨ y = v) :
    ReachIn (routeGraph G A F B u v) (4*k+2) x y := by
  apply R.within hb hx hy he hxb hyb
  intro a b hab hbb hal hbl e
  have allow (w : V) (hw : w ∉ R.live ∨ w = x ∨ w = y) : w ∉ A ∨ w = u ∨ w = v := by
    rcases hw with h|rfl|rfl
    · exact Or.inl (fun h' => h (hA h'))
    · exact hxa
    · exact hya
  apply codegree_hop (hf := hf) (hx := hab) (hy := hbb) (hx' := allow _ hal) (hy' := allow _ hbl)
  have := quota a b
  have hc : D ≤ (G.neighborFinset a ∩ G.neighborFinset b).card := e.2
  omega

end Erdos184.Router