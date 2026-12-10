import Submission.UpWord

/-! Lifting disjoint exact-length routes to copies of the two-apex expansion. -/
namespace E571.Up
noncomputable section
open Function Finset SimpleGraph
open scoped Classical
variable {V W U : Type} {G : SimpleGraph V} {P : Pattern} {k l : ℕ}

theorem inj_elim {f : W → V} {g : U → V} (hf : Injective f) (hg : Injective g)
    (h : ∀ w u, f w ≠ g u) : Injective (Sum.elim f g) := by
  rintro (a|a) (b|b) eq
  · exact congrArg Sum.inl (hf eq)
  · exact (h _ _ eq).elim
  · exact (h _ _ eq.symm).elim
  · exact congrArg Sum.inr (hg eq)

def inside (r : P.E → Word V (k+1)) (z : P.E × Fin k) := val (r z.1) (z.2.val+1)

theorem lift_routes (u : Bool ⊕ P.V → V) (hu : Injective u) (r : P.E → Word V (k+1))
    (hr : ∀ e, Arc G (r e)) (he : ∀ e, ends (r e) = (u (.inr (P.src e)),u (.inr (P.dst e))))
    (hs : ∀ v, G.Adj (u (.inl (P.side v))) (u (.inr v))) (hi : Injective (inside r))
    (hdis : ∀ w z, u w ≠ inside r z) : P.qgraph k ⊑ G := by
  let f : P.QV k → V := Sum.elim (fun b => u (.inl b)) (Sum.elim (fun v => u (.inr v)) (inside r))
  have hf : Injective f := by
    refine inj_elim (hu.comp Sum.inl_injective) (inj_elim (hu.comp Sum.inr_injective) hi (fun _ => hdis _)) ?_
    rintro b (v|z)
    · intro h; have := hu h; contradiction
    · exact hdis _ _
  have hpos (e : P.E) (j : ℕ) (hj : j ≤ k+1) : f (P.pos k e j) = val (r e) j := by
    dsimp [Pattern.pos]; split_ifs with h0 h
    · subst j; exact (congrArg Prod.fst (he e)).symm
    · change val (r e) (j-1+1) = _; rw [Nat.sub_add_cancel (by omega)]
    · have hjj : j = k+1 := by omega
      subst j; exact (congrArg Prod.snd (he e)).symm
  have hedge (a : P.QE k) : G.Adj (f (P.qfrom k a)) (f (P.qto k a)) := by
    rcases a with v|⟨e,j⟩
    · exact hs v
    · change G.Adj (f (P.pos k e j)) (f (P.pos k e (j+1)))
      rw [hpos _ _ (by omega),hpos _ _ (by omega)]; exact hr _ _ (by omega)
  refine ⟨⟨⟨f,?_⟩,hf⟩⟩; intro a b hh
  rcases (fromRel_adj ..).mp hh with ⟨_,⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩⟩
  · exact hedge _
  · exact (hedge _).symm

def Route (G : SimpleGraph V) (l : ℕ) (x y : V) (Z : Finset V) :=
  ∃ p : Word V l, Arc G p ∧ Injective p ∧ ends p = (x,y) ∧ ∀ i, 0 < i → i < l → val p i ∉ Z

def room (P : Pattern) (k : ℕ) := Fintype.card (Bool ⊕ P.V) + Fintype.card P.E * k

/-- Greedy routing, retaining both stars, all branch vertices and all used interiors. -/
theorem lift_flexible (u : Bool ⊕ P.V → V) (hu : Injective u)
    (hs : ∀ v, G.Adj (u (.inl (P.side v))) (u (.inr v)))
    (hr : ∀ e Z, Z.card ≤ room P k → Route G (k+1) (u (.inr (P.src e))) (u (.inr (P.dst e))) Z) :
    P.qgraph k ⊑ G := by
  classical
  let pool := univ.image u
  have aux (s : Finset P.E) : ∃ r : P.E → Word V (k+1),
      (∀ e ∈ s, Arc G (r e) ∧ Injective (r e) ∧ ends (r e) = (u (.inr (P.src e)),u (.inr (P.dst e)))) ∧
      (∀ z : P.E × Fin k, z.1 ∈ s → inside r z ∉ pool) ∧
      Set.InjOn (inside r) (↑(s ×ˢ (univ : Finset (Fin k))) : Set (P.E × Fin k)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ _ => u (.inl false),by simp,by simp,by simp⟩
    | @insert e s he ih =>
      obtain ⟨r,hgood,hno,hsep⟩ := ih
      let t := s ×ˢ (univ : Finset (Fin k))
      let Z := pool ∪ t.image (inside r)
      have hZ : Z.card ≤ room P k := by
        refine (card_union_le ..).trans (add_le_add card_image_le (card_image_le.trans ?_))
        simpa [t] using Nat.mul_le_mul_right k (card_le_univ s)
      obtain ⟨p,hp,hip,hend,hh⟩ := hr e Z hZ
      let r' := Function.update r e p
      have hin (i : Fin k) := hh (i.val+1) (by omega) (by omega)
      have hnew (i j : Fin k) (a : P.E) (ha : a ∈ s) : val p (i.val+1) ≠ inside r (a,j) := by
        intro hx; apply hin i; rw [hx]; exact mem_union_right _ (mem_image_of_mem _ (show (a,j) ∈ t by simp [t,ha]))
      refine ⟨r',?_,?_,?_⟩
      · intro a ha; rcases mem_insert.mp ha with rfl|ha
        · simpa [r'] using And.intro hp (And.intro hip hend)
        · simpa [r',ne_of_mem_of_not_mem ha he] using hgood a ha
      · rintro ⟨a,i⟩ ha; rcases mem_insert.mp ha with rfl|ha
        · simpa [inside,r'] using (fun h => hin i (mem_union_left _ h) : val p (i.val+1) ∉ pool)
        · simpa [inside,r',ne_of_mem_of_not_mem ha he] using hno (a,i) ha
      · rintro ⟨a,i⟩ ha ⟨b,j⟩ hb eq
        obtain ha|ha := mem_insert.mp (mem_product.mp ha).1
        all_goals obtain hb|hb := mem_insert.mp (mem_product.mp hb).1
        all_goals dsimp only at ha hb
        · subst a; subst b; simp only [inside,r',update_self] at eq
          have := idx_eq_of_val_eq hip (i := i.val+1) (j := j.val+1) (by omega) (by omega) eq
          exact Prod.ext rfl (Fin.ext (Nat.add_right_cancel this))
        · subst a; exfalso; apply hnew i j b hb; simpa [inside,r',ne_of_mem_of_not_mem hb he] using eq
        · subst b; exfalso; apply hnew j i a ha; simpa [inside,r',ne_of_mem_of_not_mem ha he] using eq.symm
        · apply hsep (by simp [ha]) (by simp [hb]); simpa [inside,r',ne_of_mem_of_not_mem ha he,ne_of_mem_of_not_mem hb he] using eq
  obtain ⟨r,h,hno,hsep⟩ := aux univ
  exact lift_routes u hu r (fun e => (h e (mem_univ _)).1) (fun e => (h e (mem_univ _)).2.2) hs
    (fun _ _ eq => hsep (by simp) (by simp) eq) (fun w z eq => hno z (mem_univ _) (eq ▸ mem_image_of_mem _ (mem_univ w)))

end
end E571.Up
