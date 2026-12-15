import Submission.Project
import Submission.Sharp
import Submission.ShotMath

/-! # Possible configurations of a generic extremal edge -/
noncomputable section
namespace Erdos1083
open Module

variable {K I : Type} [Field K] [CharZero K] [Fintype I]
    {X Y : Plane I K} {B : LinearMap.BilinForm K (I → K)}
    {F : Subfield K} {x y : Finset K} {d a b p i q j : ℕ}

omit [CharZero K] in
/-- A fixed core, if one exists, is unique. We can include its coordinates in the
parameters before choosing any generic projections. -/
private lemma core_params (F : Subfield K) (X : Plane I K) (hx : ¬DefOver F X) :
    ∃ u : Finset K, (∀ z ∈ u, z ∈ F) ∧ ∀ G : Subfield K, (∀ z ∈ u, z ∈ G) →
      ∀ D : Plane I K, Core F X D → DefOver G D := by
  by_cases he : ∃ D, Core F X D
  · obtain ⟨D,hd⟩ := he
    obtain ⟨c⟩ := exists_chart D (Fintype.card_fin _)
    refine ⟨entries c.vec,c.def_entries.mp hd.1,fun G hG U hU => ?_⟩
    rw [le_antisymm (hd.maximal hx hU.1 hU.2.1) (hU.maximal hx hd.1 hd.2.1)]
    exact c.def_entries.mpr hG
  exact ⟨∅,by simp,fun _ _ D hD => (he ⟨D,hD⟩).elim⟩

omit [CharZero K] in
lemma Trial.adj_chart {J : Type} [Fintype J] (h : Trial F B X Y x y d a b) (c : Chart Y J) :
    adj F (entries c.vec) = adj F y := by
  exact le_antisymm (adj_le (le_adj F y) (c.def_entries.mp h.ydef))
    (adj_le (le_adj F _) (h.ysmall _ (le_adj F _) (c.defined F)))

omit [CharZero K] in
lemma Trial.with_chart {J : Type} [Fintype J] (h : Trial F B X Y x y d a b) (c : Chart Y J) :
    Trial F B X Y x (entries c.vec) d a b := by
  classical
  refine { h with ydef := c.defined F, ysmall := fun _ _ h' => c.def_entries.mp h', ban := ?_ }
  have eq : adj F (x ∪ entries c.vec) = adj F (x ∪ y) := by
    rw [Finset.union_comm, adj_union,h.adj_chart, ← adj_union, Finset.union_comm]
  constructor
  · intro t ht i j r hr hw hi hj
    rw [eq] at ht
    rw [h.adj_chart] at hj
    exact h.ban.joint t ht hr hw hi hj
  · intro s t hs ht p i q j hp hq hr hw hi hj
    rw [h.adj_chart] at ht hi
    exact h.ban.mix s t hs ht hp hq hr hw hi hj

/-- The rank inequalities for a generic projection of `X`. -/
structure Profile (F : Subfield K) (B : LinearMap.BilinForm K (I → K))
    (X Y : Plane I K) (x y : Finset K) (a b p i : ℕ) : Prop where
  shot : Shot F x y p i
  size : i+1 ≤ a+b
  null : i+1 = a+b → IsoPlane B Y
  core : p=1 ∧ (i+1=a+b ∨ (i+2=a+b ∧ ¬IsoPlane B Y)) → ∃ H, Core F Y H
  contain : IsoPlane B X → p=1 → i+1=a+b →
    ∀ D U : Plane I K, Core F Y D → Core F X U → U ≤ D

lemma Trial.profile (h : Trial F B X Y x y d a b) :
    ∃ p i, Profile F B X Y x y a b p i := by
  classical
  have := h.big
  have : Uncountable K := F.subtype.injective.uncountable
  obtain ⟨u,hu,gu⟩ := core_params F X h.not_def
  obtain ⟨v,hv,gv⟩ := core_params F Y h.swap.not_def
  obtain ⟨c⟩ := exists_chart Y (Fintype.card_fin _)
  obtain ⟨G,z,p,i,hc,hg,hcl,hb,hz,hno,sh,hm,hr,_,_,hr₁,hr₂⟩ :=
    project h.closed h.big h.form h.sym h.xdef c rfl (u ∪ v) (by
      intro w hw; exact (Finset.mem_union.mp hw).elim (hu w) (hv w)) h.edge h.no
  have h' := h.with_chart c
  have hY := (h'.ranks h'.not_free).2
  obtain ⟨bnd,hn,cr⟩ := sharp h' c rfl (h.hb.trans (Nat.le_of_lt hY)) hc hg hcl hb hz hno hr hr₁ hr₂
  unfold Shot at sh
  rw [h.adj_chart] at sh
  refine ⟨p,i,sh,bnd,hn,cr,?_⟩
  intro hX hp hi D U hd he
  exact sharp_le h hg hb hz hr₁ hX (hn hi) hp hi D
    (gv G (fun _ hw => hm _ (Finset.mem_union_right _ hw)) D hd) hd.2.1 U
    (gu G (fun _ hw => hm _ (Finset.mem_union_left _ hw)) U he) he.2.1 hd.2.2

/-- Enlarging a plane along a base-field subspace saves the missing dimension. -/
private lemma enlarge (h : Trial F B X Y x y d a b) {D : Plane I K}
    (hd : DefOver F D) (hl : D ≤ Y) (hn : IsoPlane B Y) (hne : ¬ D ≤ X) :
    ∃ p i, Shot F x y p i ∧ i + 2 ≤ a+b := by
  obtain ⟨c⟩ := exists_chart Y (Fintype.card_fin _)
  let X' := X ⊔ D
  have hp : Perp B X' Y := sup_le (show X ≤ ann B Y from h.edge)
    (show D ≤ ann B Y from hl.trans (show Y ≤ ann B Y from hn))
  have hno : ¬Perp B (hull F X') (hull F Y) := by
    intro h'
    exact h.no (h'.sub (hull_le (hull_def F X') (le_sup_left.trans (le_hull F X'))) le_rfl)
  obtain ⟨G,z,p,i,_,_,_,hb,hz,_,sh,_,_,_,_,_,hr⟩ :=
    project h.closed h.big h.form h.sym (h.xdef.sup (hd.mono (le_adj F x))) c rfl ∅ (by simp) hp hno
  unfold Shot at sh
  rw [h.adj_chart] at sh
  refine ⟨p,i,sh,?_⟩
  have H := ann_finrank h.nd Y
  have hdim := h.dim
  have hey := h.right.null hn
  have had := h.ad
  have hbd := h.bd
  have hbb := h.hb
  have hxx := Submodule.finrank_lt_finrank_of_lt
    (show X < X' from lt_of_le_not_ge le_sup_left (fun e => hne (le_sup_right.trans e)))
  unfold X' at hxx
  have hm : z ∈ ann B Y := hp _ hz
  have hg := hb.mono (le_adj G (entries c.vec))
  have hdy := (c.defined G).ann hg
  by_cases ix : IsoPlane B X
  · have iz : IsoPlane B X' := by
      show X ⊔ D ≤ ann B (X ⊔ D)
      rw [ann_sup]
      apply sup_le
      · exact le_inf ix (h.edge.sub le_rfl hl)
      · exact le_inf ((h.edge.swap h.sym).sub hl le_rfl) (hn.sub hl)
    have := h.left.null ix
    have hh := rank_quad hdy hg h.sym hm (iz _ hz _ hz)
      (by intro h'; have := iso_dim h.nd h'; omega)
    omega
  · have := (h.left.quad ix).2
    have := rank_vec hdy hm
    omega

/-- There are two possible sharp configurations. The left plane contains the
fixed part of the right one. Unless it is totally null itself, it too is a
one-dimensional extension of a fixed subspace. -/
structure Narrow (F : Subfield K) (B : LinearMap.BilinForm K (I → K)) (X Y : Plane I K)
    (a b : ℕ) : Prop where
  le : a ≤ b
  null : IsoPlane B Y
  common : ∃ H, Core F Y H ∧ H ≤ X
  extra : ¬IsoPlane B X → a < b ∧ ∃ G, Core F X G

private theorem refine_profile (h : Trial F B X Y x y d a b)
    (l : Profile F B X Y x y a b p i) (r : Profile F B Y X y x b a q j)
    (hp : p = 1) (hq : q = 1) (hi : i + 1 = a+b) : Narrow F B X Y a b := by
  have hn := l.null hi
  obtain ⟨D,hd⟩ := l.core ⟨hp, Or.inl hi⟩
  have hl : D ≤ X := by
    by_contra ne
    obtain ⟨p',i',sh,hs⟩ := enlarge h hd.1 hd.2.1 hn ne
    have hcc := shot_arith h.ha h.hb sh.pos r.shot.pos (by omega) (by have := r.size; omega)
      (sh.block r.shot h.ban)
    have hj : j+1 = b+a := by omega
    obtain ⟨U,hu⟩ := r.core ⟨hq, Or.inl hj⟩
    exact ne ((r.contain hn hq hj U D hu hd).trans hu.2.1)
  have hdd := hd.2.2.trans (h.right.null hn)
  have hbd := h.bd
  have had := h.ad
  have hxx : D ≤ rad B X := le_inf hl (hd.2.1.trans (show Y ≤ ann B X from h.edge.swap h.sym))
  have lt (h' : ¬IsoPlane B X) : a < b := by
    have := h.left.quad h'
    have := Submodule.finrank_mono hxx
    omega
  have hab : a ≤ b := by
    by_cases ih : IsoPlane B X
    · have : D < X := lt_of_le_of_ne hl (fun e => h.not_def (e ▸ hd.1))
      have := Submodule.finrank_lt_finrank_of_lt this
      have := h.left.null ih
      omega
    exact (lt ih).le
  refine ⟨hab, hn, ⟨D,hd,hl⟩, fun h' => ⟨lt h',?_⟩⟩
  have hjs := r.size
  have hj := shot_arith' h.ha h.hb l.shot.pos r.shot.pos l.size (by omega)
    (l.shot.block r.shot h.ban) hab
  exact r.core ⟨hq, by by_cases e : j+1=b+a; exact Or.inl e; exact Or.inr ⟨by omega,h'⟩⟩

theorem Trial.classify (h : Trial F B X Y x y d a b) :
    Narrow F B X Y a b ∨ Narrow F B Y X b a := by
  obtain ⟨p,i,l⟩ := h.profile
  obtain ⟨q,j,r⟩ := h.swap.profile
  obtain ⟨hp,hq,hi|hj⟩ := shot_arith h.ha h.hb l.shot.pos r.shot.pos l.size
    (by have := r.size; omega) (l.shot.block r.shot h.ban)
  · exact Or.inl (refine_profile h l r hp hq hi)
  · exact Or.inr (refine_profile h.swap r l hq hp (by omega))

end Erdos1083
