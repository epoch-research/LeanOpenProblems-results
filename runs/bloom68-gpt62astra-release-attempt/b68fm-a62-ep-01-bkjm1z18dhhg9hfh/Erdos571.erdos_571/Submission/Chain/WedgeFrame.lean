import Submission.Chain.WedgeGrove

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Thin first the ports in each hub, then the hubs at each top, then the
tops. In this way *all* ports of the retained forest have a common linear
rich neighborhood. Reserve a second forest there and realize the cross-pairs
one at a time, with no repeated interior or short pin. -/
namespace SC.Wedge
open Finset
open scoped Classical
noncomputable section

def down {I J E I' J' E' : Type} (f : I ↪ I') (g : I → J ↪ J') (h : I → J → E ↪ E') :
    Node I J E ↪ Node I' J' E' where
  toFun | .top i => .top (f i) | .hub (i,j) => .hub (f i,g i j)
        | .leaf (i,j,s) => .leaf (f i,g i j,h i j s)
  inj' := by
    rintro (i|⟨i,j⟩|⟨i,j,s⟩) (u|⟨u,v⟩|⟨u,v,w⟩) eq <;> simp_all
    · obtain ⟨rfl,hj⟩ := eq; exact (g i).injective hj
    · obtain ⟨rfl,hj,hs⟩ := eq; obtain rfl := (g i).injective hj; exact ⟨rfl,(h i j).injective hs⟩

def Grove.restrict {H X S I J E I' J' E'} (t : Grove H X S I' J' E')
    (f : I ↪ I') (g : I → J ↪ J') (h : I → J → E ↪ E') : Grove H X S I J E where
  val := (down f g h).trans t.val
  crown i := t.crown (f i)
  bud | (i,j) => t.bud (f i,g i j)
  port | (i,j,s) => t.port (f i,g i j,h i j s)

theorem thin_grove (K L q : ℕ) : ∃ n m e c : ℕ, ∀ {H o d M} (D : Core H o K L d M), 0<d →
    Grove H D.X D.X (Fin n) (Fin m) (Fin e) →
    ∃ g : Grove H D.X D.X (Fin q) (Fin q) (Fin q), ∃ S ⊆ D.X, d ≤ c*S.card ∧
      ∀ p, ∀ y ∈ S, Rich H M (g.val (.leaf p)) y := by
  obtain ⟨e,c₁,te⟩ := thin K L q
  obtain ⟨m,c₂,tm⟩ := thin K c₁ q
  obtain ⟨n,c₃,tn⟩ := thin K c₂ q
  refine ⟨n,m,e,c₃,?_⟩
  intro H o d M D hd t
  have once (i : Fin n) (j : Fin m) := te hd D.X (fun s ↦ friends H M D.X (t.val (.leaf (i,j,s))))
    D.small (fun _ ↦ filter_subset ..) (fun s ↦ D.degree _ (mem_inter.mp (t.port _)).1)
  choose f₁ S₁ hX₁ hc₁ h₁ using once
  have twice (i : Fin n) := tm hd D.X (S₁ i) D.small (hX₁ i) (hc₁ i)
  choose f₂ S₂ hX₂ hc₂ h₂ using twice
  obtain ⟨f₃,S,hX,hc,h₃⟩ := tn hd D.X S₂ D.small hX₂ hc₂
  refine ⟨t.restrict f₃ (fun i ↦ f₂ (f₃ i)) (fun i j ↦ f₁ (f₃ i) (f₂ (f₃ i) j)),S,hX,hc,?_⟩
  rintro ⟨i,j,s⟩ y hy
  exact (mem_filter.mp (h₁ _ _ s (h₂ _ j (h₃ i hy)))).2

private theorem finish {H o K L d M I} [Fintype I] (D : Core H o K L d M) {S : Finset ℕ} (hS : S ⊆ D.X)
    (a : Grove H D.X D.X I I I) (b : Grove H D.X S I I I)
    (dis : ∀ u v, a.val u ≠ b.val v)
    (cross : ∀ p q, Rich H M (a.val (.leaf p)) (b.val (.leaf q)))
    (hM : Fintype.card (Bool × Cell I) + Fintype.card (Gap I) ≤ M) : Nonempty (Frame H o I) := by
  let vf (p : Bool × Cell I) : ℕ := if p.1 then b.val p.2 else a.val p.2
  have vi : Function.Injective vf := by
    rintro ⟨z,u⟩ ⟨w,v⟩ eq; cases z <;> cases w <;> simp [vf] at eq ⊢
    · exact eq
    · exact (dis _ _ eq).elim
    · exact (dis _ _ eq.symm).elim
    · exact eq
  let v : (Bool × Cell I) ↪ ℕ := ⟨vf,vi⟩
  have topX (z : Bool) (i : I) : v (z,.top i) ∈ D.X := by cases z; exact a.crown _; exact b.crown _
  have leafX (z : Bool) (p : Port I) : v (z,.leaf p) ∈ D.X := by
    cases z; exact (mem_inter.mp (a.port _)).1; exact hS (mem_inter.mp (b.port _)).1
  have bud (z : Bool) (p : I × I) : v (z,.hub p) ∈ H.nb (v (z,.top p.1)) := by cases z; exact a.bud _; exact b.bud _
  have port (z : Bool) (p : Port I) : v (z,.leaf p) ∈ H.nb (v (z,.hub (p.1,p.2.1))) := by
    cases z; exact (mem_inter.mp (a.port _)).2; exact (mem_inter.mp (b.port _)).2
  let mid (p : Gap I) := H.nb (v (p.2.1,.leaf p.2.2.1)) ∩ H.nb (v (!p.2.1,.leaf p.2.2.2))
  have cap (p : Gap I) : M ≤ (mid p).card := by
    rcases p with ⟨id,z,p,q⟩; cases z
    · exact (cross p q).2
    · exact (rich_symm (cross q p)).2
  let Q := univ.image v
  have hQ : Q.card ≤ Fintype.card (Bool × Cell I) := by simpa [Q] using card_image_le (s:=univ) (f:=v)
  obtain ⟨w,hw⟩ := reserve Q (fun p x ↦ x ∈ mid p) (by
    intro p U hu; obtain ⟨x,hx,hn⟩ := fresh_of_card (S:=mid p) (Q:=U) (by have := cap p; omega); exact ⟨x,hn,hx⟩)
  let u := sumEmb v w (fun i j e ↦ (hw j).1 (mem_image.mpr ⟨i,mem_univ _,e⟩))
  refine ⟨⟨u,?_,?_⟩⟩
  · rintro (⟨z,n⟩|p)
    · cases n with
      | top i =>
        change v _ ∈ H.verts ∧ H.side (v (z,.top i)) = xor false o
        simpa using D.typed _ (topX z i)
      | leaf p =>
        change v _ ∈ H.verts ∧ H.side (v (z,.leaf p)) = xor false o
        simpa using D.typed _ (leafX z p)
      | hub p =>
        obtain ⟨hv,he⟩ := mem_filter.mp (bud z p)
        refine ⟨hv,?_⟩
        change H.side (v (z,.hub p)) = xor true o
        simpa [(D.typed _ (topX z p.1)).2] using side_adj he
    · obtain ⟨hv,he⟩ := mem_filter.mp (mem_inter.mp (hw p).2).1
      refine ⟨hv,?_⟩
      change H.side (w p) = xor true o
      simpa [(D.typed _ (leafX p.2.1 p.2.2.1)).2] using side_adj he
  · intro x y edge
    cases edge with
    | th z i j => exact (mem_filter.mp (bud z (i,j))).2
    | hl z i j s => exact (mem_filter.mp (port z (i,j,s))).2
    | left id z p q => exact Or.symm (mem_filter.mp (mem_inter.mp (hw (id,z,p,q)).2).1).2
    | right id z p q => exact Or.symm (mem_filter.mp (mem_inter.mp (hw (id,z,p,q)).2).2).2

/-- Uniform finite forcing of the two-zone menu. The thresholds do not depend
on the host, its order, or its degree scale. -/
theorem frame_of_core (K L q : ℕ) : ∃ M₀ d₀ : ℕ, ∀ {H o M d}, Core H o K L d M →
    M₀ ≤ M → d₀ ≤ d → Nonempty (Frame H o (Fin q)) := by
  obtain ⟨n,m,e,c,thin'⟩ := thin_grove K L q
  let I := Fin q
  let B := Fintype.card (Cell I)
  obtain ⟨M₁,d₁,build₁⟩ := grove_exists K L L 0 (Fin n) (Fin m) (Fin e)
  obtain ⟨M₂,d₂,build₂⟩ := grove_exists K L c B I I I
  let budget := Fintype.card (Bool × Cell I) + Fintype.card (Gap I)
  refine ⟨M₁+M₂+budget,d₁+d₂+1,?_⟩
  intro H o M d D hM hd
  obtain ⟨x,hx⟩ := D.nonempty
  have hlin := (D.degree x hx).trans (Nat.mul_le_mul_left L (card_filter_le ..))
  obtain ⟨t,_⟩ := build₁ D (by omega) (by omega) D.X Subset.rfl hlin ∅ (by simp)
  obtain ⟨a,S,hS,hs,hcross⟩ := thin' D (by omega) t
  let Q := univ.image a.val
  have hQ : Q.card ≤ B := by simpa [Q,B] using card_image_le (s:=univ) (f:=a.val)
  obtain ⟨b,hb⟩ := build₂ D (by omega) (by omega) S hS hs Q hQ
  exact finish D hS a b (fun u v eq ↦ hb v (mem_image.mpr ⟨u,mem_univ _,eq⟩))
    (fun p q ↦ hcross p _ (mem_inter.mp (b.port q)).1) (show budget ≤ M by omega)

end
end SC.Wedge
