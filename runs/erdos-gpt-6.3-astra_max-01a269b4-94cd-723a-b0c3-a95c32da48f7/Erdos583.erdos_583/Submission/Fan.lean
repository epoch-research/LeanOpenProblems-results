import Submission.Arms

/-!
## Rotation with one missing edge

Consider a missing edge `yx`. Its end `x` can move to `z` whenever one
of the arms at `y` has end `x` and uses `yz` (a pivot). If instead `x`
is an end of a path avoiding `y`, we can fill the edge (an escape).
In either case no old path ending at `y` loses its end or changes length.
-/

namespace Erdos583
variable {V : Type*} {x y z : V} {E : Multiset (Sym2 V)} {r t f : Multiset V}
  {A : Multiset (V × V)} {k : Multiset ℕ}

namespace Arms

theorem spokes (d : Arms y E t A f k) :
    (A.map Prod.snd).map (fun z => s(y,z)) ≤ E := by
  induction d with
  | empty => exact Multiset.zero_le _
  | away _ _ _ ih => exact ih.trans (Multiset.le_add_left _ _)
  | point _ ih => exact ih
  | tip _ _ _ ih =>
    simp only [Multiset.map_cons]
    exact Multiset.cons_le_cons _ (ih.trans (Multiset.le_add_left _ _))
  | pass _ _ _ _ ih =>
    simp only [Multiset.map_cons]
    exact Multiset.cons_le_cons _ (Multiset.cons_le_cons _ (ih.trans (Multiset.le_add_left _ _)))

theorem spoke (d : Arms y E t A f k) (hz : z ∈ A.map Prod.snd) : s(y,z) ∈ E :=
  Multiset.mem_of_le d.spokes (Multiset.mem_map.mpr ⟨z,hz,rfl⟩)

theorem ends (d : Arms y E t A f k) (P : V → Prop) [DecidablePred P] (hy : ¬P y) :
    t.countP P = (A.map Prod.fst).countP P + f.countP P := by
  induction d with
  | empty => simp
  | point _ ih => simp only [Multiset.countP_cons_of_neg _ hy, ih]
  | away _ _ _ ih | tip _ _ _ ih | pass _ _ _ _ ih =>
    simp only [Multiset.countP_cons, Multiset.map_cons, ih, if_neg hy, add_zero]
    ac_rfl

/-- The undirected incidences underlying the arcs. -/
def pairs (A : Multiset (V × V)) := A.map (fun p => s(p.1,p.2))

/-- A pivot changes the direction, but not the undirected incidence. -/
theorem pivot_pair (d : Arms y E (x ::ₘ r) A f k) (hg : s(y,x) ∉ E)
    (ha : s(x,z) ∈ pairs A) :
    ∃ F B, s(y,x) ::ₘ E = s(y,z) ::ₘ F ∧ Arms y F (z ::ₘ r) B f k ∧ pairs B = pairs A := by
  obtain ⟨⟨a,b⟩,hab,h⟩ := Multiset.mem_map.mp ha
  change s(a,b) = s(x,z) at h
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨F,r',B,hF,hr,rfl,d'⟩ := d.pivot hab
    have : r = r' := (Multiset.cons_inj_right _).mp hr
    subst r'
    exact ⟨_,_,by rw [hF, Multiset.cons_swap],d',by simp [pairs, Sym2.eq_swap (a := a) (b := b)]⟩
  · exact (hg (d.spoke (Multiset.mem_map.mpr ⟨_,hab,rfl⟩))).elim

/-- A possible position of the moving end with a fixed multiset of arms' incidences. -/
def Position (y : V) (H : Multiset (Sym2 V)) (r f : Multiset V) (k : Multiset ℕ)
    (A : Multiset (V × V)) (u : V) : Prop :=
  ∃ F B, H = s(y,u) ::ₘ F ∧ Arms y F (u ::ₘ r) B f k ∧ pairs B = pairs A

variable {H : Multiset (Sym2 V)} {u : V}

theorem Position.mem (hp : Position y H r f k A u) : s(y,u) ∈ H := by
  obtain ⟨_,_,rfl,_,_⟩ := hp
  exact Multiset.mem_cons_self _ _

theorem Position.move (hp : Position y H r f k A u) (hd : H.Nodup) (ha : s(u,z) ∈ pairs A) :
    Position y H r f k A z := by
  obtain ⟨F,B,rfl,d,h⟩ := hp
  obtain ⟨F',B',hf,d',hb⟩ := d.pivot_pair (Multiset.nodup_cons.mp hd).1 (h.symm ▸ ha)
  exact ⟨F',B',hf,d',hb.trans h⟩

theorem Position.fill (hp : Position y H r f k A u) (hu : u ∈ f) :
    ∃ B f' k', Arms y H (y ::ₘ r) B f' k' ∧ k ⊆ k' := by
  obtain ⟨_,_,rfl,d,_⟩ := hp
  obtain ⟨r',B,f',k',hr,d',hk⟩ := d.escape hu
  have : r = r' := (Multiset.cons_inj_right _).mp hr
  subst r'
  exact ⟨_,_,_,d',hk⟩

/-- Fan restoration, or a quantitative obstruction consisting solely of neighbors of `y`.
The set `X` contains the original source and has fewer ends than vertices. -/
theorem fan_positions [Fintype V] [DecidableEq V] (d : Arms y E (x ::ₘ r) A f k)
    (hd : (s(y,x) ::ₘ E).Nodup) (hy : s(y,y) ∉ s(y,x) ::ₘ E) :
    (∃ B f' k', Arms y (s(y,x) ::ₘ E) (y ::ₘ r) B f' k' ∧ k ⊆ k') ∨
    ∃ X : Finset V, x ∈ X ∧ (∀ v ∈ X, s(y,v) ∈ s(y,x) ::ₘ E) ∧
       (x ::ₘ r).countP (· ∈ X) + 1 ≤ X.card ∧
       ∀ v ∈ X, Position y (s(y,x) ::ₘ E) r f k A v := by
  classical
  let P := Position y (s(y,x) ::ₘ E) r f k A
  have px : P x := ⟨E,A,rfl,d,rfl⟩
  by_cases hf : ∃ u ∈ f, P u
  · obtain ⟨u,hu,pu⟩ := hf
    exact .inl (Position.fill pu hu)
  let X := Finset.univ.filter P
  have hx (v : V) : v ∈ X ↔ P v := by simp [X]
  have hr (v : V) (hv : v ∈ X) : s(y,v) ∈ s(y,x) ::ₘ E := Position.mem ((hx v).mp hv)
  refine .inr ⟨X, (hx x).mpr px, hr, ?_, fun v => (hx v).mp⟩
  have py : y ∉ X := fun h => hy (hr y h)
  have hzero : f.countP (· ∈ X) = 0 :=
    Multiset.countP_eq_zero.mpr fun a ha pa => hf ⟨a,ha,(hx a).mp pa⟩
  have hbal : (A.map Prod.fst).countP (· ∈ X) = (A.map Prod.snd).countP (· ∈ X) := by
    rw [Multiset.countP_map, Multiset.countP_map, ← Multiset.countP_eq_card_filter,
      ← Multiset.countP_eq_card_filter]
    apply Multiset.countP_congr rfl
    rintro ⟨a,b⟩ hab
    change (a ∈ X) = (b ∈ X)
    have hm : s(a,b) ∈ pairs A := Multiset.mem_map.mpr ⟨_,hab,rfl⟩
    rw [hx, hx]
    exact propext ⟨fun pa => Position.move pa hd hm,
      fun pb => Position.move pb hd (Sym2.eq_swap ▸ hm)⟩
  have hnd : (A.map Prod.snd).Nodup :=
    Multiset.Nodup.of_map _ (Multiset.nodup_of_le d.spokes (Multiset.nodup_cons.mp hd).2)
  have nh : x ∉ A.map Prod.snd := fun ha => (Multiset.nodup_cons.mp hd).1 (d.spoke ha)
  have hle : x ::ₘ (A.map Prod.snd).filter (· ∈ X) ≤ X.val := by
    rw [Multiset.cons_le_of_notMem (fun h => nh (Multiset.mem_filter.mp h).1)]
    exact ⟨(hx x).mpr px,(Multiset.le_iff_subset (hnd.filter _)).mpr fun _ hm =>
      (Multiset.mem_filter.mp hm).2⟩
  rw [d.ends _ py, hzero, add_zero, hbal, Multiset.countP_eq_card_filter]
  exact Multiset.card_le_card hle |>.trans' (by rw [Multiset.card_cons])

theorem fan [Fintype V] [DecidableEq V] (d : Arms y E (x ::ₘ r) A f k)
    (hd : (s(y,x) ::ₘ E).Nodup) (hy : s(y,y) ∉ s(y,x) ::ₘ E) :
    (∃ B f' k', Arms y (s(y,x) ::ₘ E) (y ::ₘ r) B f' k' ∧ k ⊆ k') ∨
    ∃ X : Finset V, x ∈ X ∧ (∀ v ∈ X, s(y,v) ∈ s(y,x) ::ₘ E) ∧
       (x ::ₘ r).countP (· ∈ X) + 1 ≤ X.card := by
  rcases d.fan_positions hd hy with e|⟨X,h1,h2,h3,_⟩
  · exact .inl e
  · exact .inr ⟨X,h1,h2,h3⟩

end Arms
end Erdos583
