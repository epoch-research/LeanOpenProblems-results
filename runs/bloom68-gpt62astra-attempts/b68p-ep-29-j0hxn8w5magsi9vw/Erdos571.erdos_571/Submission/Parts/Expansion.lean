import Submission.Parts.ExpansionConnector

/-! # Lifting a clean power through a link

An old powered edge selects a **distinct** link connector: simplicity recovers
the old edge, and a nonroot endpoint recovers the copy. Its internal vertices
are read backwards exactly in the swapped occurrence. -/
namespace ET

namespace Pat

/-- Ordered endpoint pairs name even the edges of a *clean power* injectively. -/
theorem vid_ep_injective (P : Pat) (t : ℕ) :
    Function.Injective (fun (p : Fin t × P.E) (s : Bool) => P.vid p.1 (P.ep p.2 s)) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ h
  have ends (s) : P.vid i (P.ep e s) = P.vid j (P.ep f s) := congrFun h s
  have eq : e = f := P.simple (funext fun s => by simpa using congrArg P.orig (ends s))
  subst f
  obtain ⟨s,a,ha⟩ := P.priv e
  have hp := ends s
  rw [ha] at hp
  have hij : i = j := by simpa [vid] using hp
  exact Prod.ext hij rfl

end Pat
namespace Expansion

/-- Three disjoint kinds of places are used by a powered expansion: apices,
old power vertices, and tagged internal positions on powered edges. -/
private def powerTags (P : Pat) (k t : ℕ) :
    (P.expand k).PV t ≃ Bool ⊕ P.PV t ⊕ ((Fin t × P.E) × Fin k) where
  toFun
    | .inl (.inl r) => .inr (.inl (.inl r))
    | .inl (.inr s) => .inl s
    | .inr (.inl a,i) => .inr (.inl (.inr (a,i)))
    | .inr (.inr (e,j),i) => .inr (.inr ((i,e),j))
  invFun
    | .inl s => .inl (.inr s)
    | .inr (.inl (.inl r)) => .inl (.inl r)
    | .inr (.inl (.inr (a,i))) => .inr (.inl a,i)
    | .inr (.inr ((i,e),j)) => .inr (.inr (e,j),i)
  left_inv := by rintro ((r|s)|⟨(a|⟨e,j⟩),i⟩) <;> rfl
  right_inv := by rintro (s|((r|⟨a,i⟩)|⟨⟨i,e⟩,j⟩)) <;> rfl

private def flipEmb (b : Bool) : Bool ↪ Bool := ⟨(· ^^ b), fun _ _ h => Bool.xor_left_inj.mp h⟩

end Expansion
namespace Link
open Expansion
variable {V : Type} {G : SimpleGraph V} {c : V → Bool} {k : ℕ} (L : Link G c k)
variable {P : Pat} {t : ℕ}

/-- Select the link edge for each powered old edge; the equation is valid
for either endpoint and for a uniformly swapped placement of the old power. -/
theorem select_edges (b : Bool) (f : P.PV t ↪ L.X ⊕ L.Y)
    (hc : ∀ v, L.side (f v) = (P.col (P.orig v) ^^ b))
    (ha : ∀ i e, L.aux.Adj (f (P.vid i (P.ep e false))) (f (P.vid i (P.ep e true)))) :
    ∃ sel : (Fin t × P.E) ↪ L.edges, ∀ i e s,
      f (P.vid i (P.ep e s)) = L.endpoint (sel (i,e)) (s ^^ b) := by
  have each (p : Fin t × P.E) : ∃ u : L.edges, ∀ s,
      f (P.vid p.1 (P.ep p.2 s)) = L.endpoint u (s ^^ b) := by
    obtain ⟨u,h₀,h₁⟩ := L.edge_of_adj (ha p.1 p.2)
    have hs : L.side (f (P.vid p.1 (P.ep p.2 false))) = b := by
      simpa [P.ec] using hc (P.vid p.1 (P.ep p.2 false))
    exact ⟨u,fun s => by cases s; exacts [by simpa [hs] using h₀,by simpa [hs] using h₁]⟩
  choose sel hs using each
  refine ⟨⟨sel,?_⟩,fun i e s => hs (i,e) s⟩
  intro p q h
  apply P.vid_ep_injective t
  funext s
  apply f.injective
  rw [hs p s,hs q s,h]

/-- Reassociate the injection supplied by the link, to keep both branches in
one summand. No avoidance choices in the host are needed during a lift. -/
private def siteEmb : Bool ⊕ (L.X ⊕ L.Y) ⊕ (L.edges × Fin k) ↪ V :=
  (Equiv.sumCongr (Equiv.refl Bool) (Equiv.sumAssoc L.X L.Y (L.edges × Fin k))).toEmbedding.trans ⟨_,L.inj⟩

private theorem siteEmb_branch (u : L.X ⊕ L.Y) : L.siteEmb (.inr (.inl u)) = L.branch u := by cases u <;> rfl

section LiftEmb
variable (b : Bool) (f : P.PV t ↪ L.X ⊕ L.Y) (sel : (Fin t × P.E) ↪ L.edges)

private def liftEmb : (P.expand k).PV t ↪ V :=
  ((powerTags P k t).toEmbedding.trans ((flipEmb b).sumMap (f.sumMap (sel.prodMap (midIndex k b))))).trans L.siteEmb

private theorem liftEmb_old (i : Fin t) (v : P.R ⊕ P.A) :
    L.liftEmb b f sel ((P.expand k).vid i (old P k v)) = L.branch (f (P.vid i v)) := by
  cases v <;> exact L.siteEmb_branch _

private theorem liftEmb_path
    (hs : ∀ i e s, f (P.vid i (P.ep e s)) = L.endpoint (sel (i,e)) (s ^^ b))
    (i : Fin t) (e : P.E) {n : ℕ} (hn : n ≤ k+1) :
    L.liftEmb b f sel ((P.expand k).vid i (Expansion.path P k e n)) = L.connector (sel (i,e)) b n := by
  rcases cases_pos hn with rfl | ⟨j,rfl⟩ | rfl
  · rw [path_zero,L.liftEmb_old,hs,connector_zero,Bool.false_xor]
  · rw [path_mid,connector_mid]; rfl
  · rw [path_last,L.liftEmb_old,hs,connector_last,Bool.true_xor]

end LiftEmb

/-- Lift an occurrence through the disjoint connectors. A single edge in the
link suffices for the parity condition, even if an apex is unused by `P`. -/
theorem lift_occurs_of_edges_nonempty (proper : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v)
    (hne : L.edges.Nonempty) (h : P.Occurs t L.aux L.side) : (P.expand k).Occurs t G c := by
  obtain ⟨f,b,hc,ha⟩ := h
  obtain ⟨sel,hs⟩ := L.select_edges b f hc ha
  let F := L.liftEmb b f sel
  have oldCol (v : P.PV t) : c (L.branch (f v)) = ((P.col (P.orig v) && parity (k+1)) ^^ L.branchHue b) := by
    rw [L.color_branch proper,hc,L.branchHue_xor proper hne]
  refine ⟨F,L.branchHue b,?_,?_⟩
  · rintro ((r|s)|⟨(a|⟨e,j⟩),i⟩)
    · exact (congrArg c (L.siteEmb_branch (f (.inl r)))).trans (oldCol (.inl r))
    · change c (L.apex (s ^^ b)) = (!(s && parity (k+1)) ^^ L.branchHue b)
      rw [Bool.not_xor,← L.branchHue_xor proper hne]
      simp [branchHue]
    · exact (congrArg c (L.siteEmb_branch (f (.inr (a,i))))).trans (oldCol (.inr (a,i)))
    · change c (L.mid (sel (i,e)) (midIndex k b j)) = (parity (j.val+1) ^^ L.branchHue b)
      simpa only [connector_mid] using
        L.color_connector proper (sel (i,e)) b (n := j.val+1) (by omega)
  · intro i q
    have rawAdj : G.Adj (F ((P.expand k).vid i (raw P k q false))) (F ((P.expand k).vid i (raw P k q true))) := by
      rcases q with ⟨e,j⟩|a
      · change G.Adj (L.liftEmb b f sel ((P.expand k).vid i (Expansion.path P k e j)))
            (L.liftEmb b f sel ((P.expand k).vid i (Expansion.path P k e (j.val+1))))
        rw [L.liftEmb_path b f sel hs i e (show j.val ≤ k+1 by omega),
            L.liftEmb_path b f sel hs i e (show j.val+1 ≤ k+1 by omega)]
        exact L.connector_adj _ b (by omega)
      · change G.Adj (L.liftEmb b f sel ((P.expand k).vid i (old P k (.inr a)))) (L.apex (P.col (.inr a) ^^ b))
        rw [L.liftEmb_old]
        simpa only [hc,Pat.orig_vid] using (L.spoke (f (P.vid i (.inr a)))).symm
    change G.Adj (F ((P.expand k).vid i (ep P k q false))) (F ((P.expand k).vid i (ep P k q true)))
    cases hq : col P k (raw P k q false)
    · simpa [ep,hq] using rawAdj
    · simpa [ep,hq] using rawAdj.symm

/-- A nonempty old edge type and positive power suffice for lifting; the
occurrence itself witnesses the required nonempty link edge set. -/
theorem lift_occurs (proper : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v)
    (ht : 0 < t) (hE : Nonempty P.E) (h : P.Occurs t L.aux L.side) : (P.expand k).Occurs t G c :=
  L.lift_occurs_of_edges_nonempty proper (L.edges_nonempty_of_occurs ht hE h) h

end Link
end ET
