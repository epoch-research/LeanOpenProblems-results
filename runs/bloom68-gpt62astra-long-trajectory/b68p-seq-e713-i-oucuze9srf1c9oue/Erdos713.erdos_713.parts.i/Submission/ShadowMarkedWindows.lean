import Submission.ShadowMarkedWords

/-! Source fibres and the complementary-window count. In the latter count
the remaining fibre is bounded by the *first* cutoff. -/
namespace Shadow713.Marked
open Finset SimpleGraph Function
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {R : Finset (V × V)}
variable (p : Prescription G R) {L T : ℕ} {c : V → Fin 5} {o z x y : V}

structure Info (p : Prescription G R) (L : ℕ) (c : V → Fin 5) (o z x : V) : Prop where
  radial : (x,o) ∈ R
  spoke : (x,z) ∈ R
  co : c o = 0
  cg : c (p.m x o) = 1
  cx : c x = 2
  ch : c (p.m x z) = 3
  cz : c z = 4
  pg : Path3 G (p.m x o) x (p.m x z) z
  ph : Path3 G (p.m x z) x (p.m x o) o
  lg : P3 G (p.m x o) z ≤ L
  lh : P3 G (p.m x z) o ≤ L

theorem info (hx : x ∈ block p L c o z) : Info p L c o z x := by
  obtain ⟨hw,hc⟩ := (mem_filter.mp hx).2
  obtain ⟨hw,hk⟩ := mem_filter.mp hw
  obtain ⟨hr,hs⟩ := (mem_wedges _).mp hw
  refine ⟨hr,hs,hc 0,hc 1,hc 2,hc 3,hc 4,window_path p hw hk.1,?_,hk.2.1,hk.2.2⟩
  exact ⟨(p.edge _ _ hs).1.symm,(p.edge _ _ hr).1,(p.edge _ _ hr).2.symm,hk.1.2.2,hk.1.1.symm,p.off _ _ hr⟩

theorem radial_fibre (q : V) : ((block p L c o z).filter fun x ↦ p.m x o = q).card ≤ L := by
  by_cases h : P3 G q z ≤ L
  · refine (card_le_card_of_injOn (t := paths3 G q z) (fun x ↦ (x,p.m x z)) ?_ (fun _ _ _ _ e ↦ congrArg Prod.fst e)).trans h
    intro x hx; obtain ⟨hx,eq⟩ := mem_filter.mp hx; exact mem_paths3.mpr (eq ▸ (info p hx).pg)
  · rw [card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)]; exact Nat.zero_le _
    intro x hx; obtain ⟨hx,e⟩ := mem_filter.mp hx; exact h (e ▸ (info p hx).lg)

theorem spoke_fibre (q : V) : ((block p L c o z).filter fun x ↦ p.m x z = q).card ≤ L := by
  by_cases h : P3 G q o ≤ L
  · refine (card_le_card_of_injOn (t := paths3 G q o) (fun x ↦ (x,p.m x o)) ?_ (fun _ _ _ _ e ↦ congrArg Prod.fst e)).trans h
    intro x hx; obtain ⟨hx,eq⟩ := mem_filter.mp hx; exact mem_paths3.mpr (eq ▸ (info p hx).ph)
  · rw [card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)]; exact Nat.zero_le _
    intro x hx; obtain ⟨hx,e⟩ := mem_filter.mp hx; exact h (e ▸ (info p hx).lh)

theorem block_cap {d : ℕ} (hd : ∀ v, deg G v ≤ d) : (block p L c o z).card ≤ d*L := by
  apply le_trans (by_fibres _ (nbr G o) (fun x ↦ p.m x o) L (fun x hx ↦ (mem_nbr ..).mpr (p.edge _ _ (info p hx).radial).2)
    (fun q _ ↦ radial_fibre p q)); exact Nat.mul_le_mul_right _ (hd _)

/-- Compatibility is tested on *ordered* pairs. A good sample passes in both
directions, so only one switched window is charged per failed test. -/
def Pass (T : ℕ) (o z x y : V) := p.m x o ≠ p.m y o ∧ p.m x z ≠ p.m y z ∧ P3 G (p.m x z) y ≤ T

def fails (L T : ℕ) (c : V → Fin 5) (o z : V) := ((block p L c o z) ×ˢ (block p L c o z)).filter
  fun xy ↦ ¬Pass p T o z xy.1 xy.2

private def switched (L T : ℕ) (c : V → Fin 5) (oz : V × V) :=
  ((block p L c oz.1 oz.2) ×ˢ (block p L c oz.1 oz.2)).filter fun xy ↦
    p.m xy.1 oz.2 ≠ p.m xy.2 oz.2 ∧ T < P3 G (p.m xy.1 oz.2) xy.2

theorem rotated {q : V} (hx : x ∈ block p L c o z) (hy : y ∈ block p L c o z)
    (e : p.m x z = q) (hne : p.m x z ≠ p.m y z) : Path3 G q z (p.m y z) y := by
  subst q; have hx' := info p hx; have hy' := info p hy
  refine ⟨(p.edge _ _ hx'.spoke).2.symm,(p.edge _ _ hy'.spoke).2,(p.edge _ _ hy'.spoke).1.symm,?_,hne,(p.off _ _ hy'.spoke).symm⟩
  intro he; have hh := (congrArg c he); rw [hx'.ch,hy'.cx] at hh; exact (by decide : (3:Fin 5) ≠ 2) hh

private abbrev Record (V : Type*) := Σ _ : V × V, V × V

private theorem switched_total {d : ℕ} (hd : ∀ v, deg G v ≤ d) :
    ∑ oz, (switched p L T c oz).card ≤ tail3 G T * (d^2*L) := by
  let S := univ.sigma (switched p L T c)
  let key (w : Record V) : Record V := ⟨(p.m w.2.1 w.1.2,w.2.2),(w.1.2,p.m w.2.2 w.1.2)⟩
  have spec {w : Record V} (hw : w ∈ S) : w.2.1 ∈ block p L c w.1.1 w.1.2 ∧ w.2.2 ∈ block p L c w.1.1 w.1.2 ∧
      (p.m w.2.1 w.1.2 ≠ p.m w.2.2 w.1.2 ∧ T < P3 G (p.m w.2.1 w.1.2) w.2.2) := by
    simpa [S,switched,and_assoc] using hw
  rw [← card_sigma,← heavy_card]; apply two_keys S (heavy G T) (fun e ↦ ball₂ G e.1.2) key (fun w ↦ w.1.1)
  · intro w hw; obtain ⟨hx,hy,he,hbig⟩ := spec hw
    exact ⟨mem_heavy (rotated p hx hy rfl he) hbig,mem_ball₂ (p.edge _ _ (info p hy).radial).1 (p.edge _ _ (info p hy).radial).2⟩
  · intro e _; exact ball₂_card hd _
  · rintro ⟨⟨q,y⟩,z,h⟩ o
    refine (card_le_card_of_injOn (t := (block p L c o z).filter fun x ↦ p.m x z = q) (fun w : Record V ↦ w.2.1) ?_ ?_).trans (spoke_fibre p q)
    · rintro ⟨⟨o',z'⟩,x',y'⟩ hw; simp only [mem_coe,mem_filter] at hw
      obtain ⟨hs,ek,eo⟩ := hw
      have ez : z' = z := congrArg (fun w : Record V ↦ w.2.1) ek
      have eq : p.m x' z' = q := congrArg (fun w : Record V ↦ w.1.1) ek
      subst o'; subst z'; exact mem_filter.mpr ⟨(spec hs).1,eq⟩
    · rintro ⟨⟨o1,z1⟩,x1,y1⟩ h1 ⟨⟨o2,z2⟩,x2,y2⟩ h2 he
      simp only [mem_coe,mem_filter] at h1 h2
      have ek := h1.2.1.trans h2.2.1.symm; have eo : o1 = o2 := h1.2.2.trans h2.2.2.symm
      have ez : z1 = z2 := congrArg (fun w : Record V ↦ w.2.1) ek
      have ey : y1 = y2 := congrArg (fun w : Record V ↦ w.1.2) ek
      dsimp at he; subst_vars; rfl

private theorem collisions {X Y : Type*} (A : Finset X) (m : X → Y) {n : ℕ}
    (h : ∀ q, (A.filter fun x ↦ m x = q).card ≤ n) :
    ((A ×ˢ A).filter fun xy ↦ m xy.1 = m xy.2).card ≤ A.card*n := by
  apply by_fibres _ A Prod.fst _ (fun a ha ↦ (mem_product.mp (mem_filter.mp ha).1).1)
  intro x _; refine (card_le_card_of_injOn (t := A.filter fun a ↦ m a = m x) Prod.snd ?_ ?_).trans (h _)
  · intro a ha; simp only [mem_coe,mem_filter,mem_product] at ha; exact mem_filter.mpr ⟨ha.1.1.2,ha.2 ▸ ha.1.2.symm⟩
  · intro a ha b hb e; simp only [mem_coe,mem_filter] at ha hb; exact Prod.ext (ha.2.trans hb.2.symm) e

/-- Global count before pruning blocks. The second cutoff does not occur
in the coefficient of the switched-window tail. -/
theorem fail_budget {d : ℕ} (hd : ∀ v, deg G v ≤ d) :
    ∑ oz : V × V, (fails p L T c oz.1 oz.2).card ≤
    (Fintype.card V)^2 * (2*(d*L)*L) + tail3 G T*(d^2*L) := by
  have per (oz : V × V) : (fails p L T c oz.1 oz.2).card ≤ 2*(d*L)*L + (switched p L T c oz).card := by
    let A := block p L c oz.1 oz.2
    let C (v : V) := (A ×ˢ A).filter fun xy ↦ p.m xy.1 v = p.m xy.2 v
    have h : fails p L T c oz.1 oz.2 ⊆ C oz.1 ∪ C oz.2 ∪ switched p L T c oz := by
      rintro ⟨x,y⟩ hw; obtain ⟨hm,hf⟩ := mem_filter.mp hw
      simp only [mem_union,C,switched,mem_filter]
      by_cases hr : p.m x oz.1 = p.m y oz.1
      · exact Or.inl (Or.inl ⟨hm,hr⟩)
      by_cases hs : p.m x oz.2 = p.m y oz.2
      · exact Or.inl (Or.inr ⟨hm,hs⟩)
      exact Or.inr ⟨hm,hs,lt_of_not_ge fun he ↦ hf ⟨hr,hs,he⟩⟩
    have hr : (C oz.1).card ≤ d*L*L := (collisions A _ (radial_fibre p)).trans (Nat.mul_le_mul_right _ (block_cap p hd))
    have hs : (C oz.2).card ≤ d*L*L := (collisions A _ (spoke_fibre p)).trans (Nat.mul_le_mul_right _ (block_cap p hd))
    grw [card_le_card h,card_union_le,card_union_le,hr,hs]; apply le_of_eq; ring
  calc
    _ ≤ _ := sum_le_sum fun oz _ ↦ per oz
    _ ≤ _ := by rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,← sq]; exact Nat.add_le_add_left (switched_total p hd) _

end
end Shadow713.Marked
