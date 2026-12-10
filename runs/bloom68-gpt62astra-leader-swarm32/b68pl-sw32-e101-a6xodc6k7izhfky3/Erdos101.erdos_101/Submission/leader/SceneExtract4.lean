import Submission.SceneGeom4

/-! Extraction of a linear family of rich spatial homothety systems. -/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Scene4

lemma popular_rich_card {L : Finset ST4.Ln} {D : Finset P} {n K : ℕ}
    (hK : 0<K) (hn : 12*K ≤ n) (hl : L.card ≤ n^2)
    (hr : ∀ u ∈ D, n ≤ K*(L.filter fun l ↦ ST4.onLine l u).card) :
    D.card ≤ 576*(2*K)^3*n := by
  let k := n/K
  have hk : 12 ≤ k := (Nat.le_div_iff_mul_le hK).mpr hn
  have hk' : k ≤ n := Nat.div_le_self ..
  have hr' (u) (hu : u∈D) : k ≤ (L.filter fun l ↦ ST4.onLine l u).card := by
    apply Nat.div_le_of_le_mul
    exact hr u hu
  have hst := ST4.rich_points D L k hk hr'
  have hst' : D.card*k^3 ≤ 576*n^4 := calc
    _ ≤ _ := hst
    _ ≤ 288*(n^2*n^2 + (n^2)^2) := by gcongr
    _ = _ := by ring
  have hs : n ≤ 2*K*k := by
    have hm := Nat.div_add_mod n K
    have hmod := Nat.mod_lt n hK
    change K*k+n%K=n at hm
    have hh := Nat.mul_le_mul_left K (show 1 ≤ k by omega)
    nlinarith only [hm,hh,hmod]
  apply Nat.le_of_mul_le_mul_right (c:=k^3) _ (by positivity)
  calc
    _ ≤ _ := hst'
    _ = 576*n^3*n := by ring
    _ ≤ 576*(2*K*k)^3*n := by gcongr
    _ = _ := by ring

def pop (X Y : Finset V) (B : Finset P) (n K : ℕ) : Finset (V×V) :=
  (Y ×ˢ Y).filter fun yz ↦ yz.1 ≠ yz.2 ∧ n ≤ 2*K^2 *
    (X.filter fun x ↦ Adj B x yz.1 ∧ Adj B x yz.2).card

def pairDir (yz : V×V) : P := dir yz.1 yz.2

def heavy (A : Finset (V×V)) (n M : ℕ) : Finset P :=
  (A.image pairDir).filter fun u ↦ n ≤ M*(fiber A pairDir u).card

lemma mem_pop {X Y B n K yz} : yz∈pop X Y B n K ↔ yz.1∈Y ∧ yz.2∈Y ∧
    yz.1≠yz.2 ∧ n ≤ 2*K^2*(X.filter fun x ↦ Adj B x yz.1 ∧ Adj B x yz.2).card := by
  simp only [pop,mem_filter,mem_product,and_assoc]

abbrev HFamily (A : Finset (V×V)) (u : P) := (fiber A pairDir u).image (hol u)

/-- The constants depend only on initial pair density. Every retained direction has many rich
    homotheties and every contributing endpoint has high degree in the original graph. -/
theorem extract (K : ℕ) (hK : 0<K) : ∃ C N : ℕ, 1 ≤ C ∧ ∀ n ≥ N,
    ∀ (X Y : Finset V) (B : Finset P), X.card ≤ n → Y.card ≤ n → B.card ≤ n →
      Cap X → Cap Y → Cap B → Set.InjOn (fun y : V ↦ y.2) Y → Set.InjOn (fun b : P ↦ b.1) B →
      n^2 ≤ K*((X ×ˢ Y).filter fun xy ↦ Adj B xy.1 xy.2).card →
      ∃ (A : Finset (V×V)) (U : Finset P),
        (∀ yz∈A, yz.1∈Y ∧ yz.2∈Y ∧ yz.1≠yz.2 ∧ n ≤ C*(X.filter fun x ↦ Adj B x yz.1).card) ∧
        U.card ≤ C*n ∧ n ≤ C*U.card ∧
        ∀ u ∈ U, n ≤ C*(HFamily A u).card ∧ (HFamily A u).card ≤ C*n ∧
          ∀ h ∈ HFamily A u, h.2 ≠ 0 ∧ n ≤ C*((allowedShifts B u).filter fun t ↦ mapH h t ∈ X.image (pr u)).card := by
  let K₀ := 4*K^2
  let K₁ := 16*K₀
  let M₀ := 576*(2*K₁)^3
  let M := 2*K₀*M₀
  let C := 32+M₀+8*K₀+4*M
  have h₀ : 0<K₀ := by dsimp [K₀]; positivity
  have h₁ : 0<K₁ := by dsimp [K₁]; positivity
  have hm₀ : 0<M₀ := by dsimp [M₀]; positivity
  refine ⟨C,12*K₁+16*K^2,by dsimp [C]; omega,?_⟩
  intro n hn X Y B hx hy hb hX hY hB iy ib hd
  let A := pop X Y B n K
  let D := A.image pairDir
  let U := heavy A n M
  have hs : n^2 ≤ K₀*A.card := by
    apply (many_common (show 4*K^2≤n by omega) hK X Y (Adj B) hx hy hd).trans_eq
    congr 2
    ext yz; simp [A,pop]
  have ha {yz : V×V} (h : yz∈A) := mem_pop.mp h
  have hg {yz : V×V} (h : yz∈A) : n ≤ K₀*(goodX X B yz.1 yz.2).card := by
    have ht := common_le_good hX B (show yz.1.2 ≠ yz.2.2 from fun h' ↦ (ha h).2.2.1 (iy (ha h).1 (ha h).2.1 h'))
    have hs := Nat.mul_le_mul_left (2*K^2) ht
    dsimp [K₀]; nlinarith only [hn,(ha h).2.2.2,hs,Nat.zero_le (12*K₁)]
  have hd' : D.card ≤ M₀*n := by
    apply popular_rich_card h₁ (by omega) (L:=Secs B) ?_ ?_
    · apply (card_image_le ..).trans ((card_filter_le ..).trans ?_)
      rw [card_product,pow_two]; exact Nat.mul_le_mul hb hb
    · intro u hu
      obtain ⟨yz,he,rfl⟩ := mem_image.mp hu
      have hh := good_le_rays X ib (show yz.1.2 ≠ yz.2.2 from fun hh ↦ (ha he).2.2.1 (iy (ha he).1 (ha he).2.1 hh))
      have hu := hh.trans (rays_sec_card hB ib (pairDir yz))
      exact (hg he).trans ((Nat.mul_le_mul_left K₀ hu).trans_eq (by dsimp [K₁]; ring))
  have prop : ∀ yz∈A, yz.1∈Y ∧ yz.2∈Y ∧ yz.1≠yz.2 := fun yz hyz ↦ ⟨(ha hyz).1,(ha hyz).2.1,(ha hyz).2.2.1⟩
  have hdir (u : P) : (fiber A pairDir u).card ≤ 4*n := (dir_fiber_le hY iy A prop u).trans (Nat.mul_le_mul_left _ hy)
  have hu' : n ≤ (2*K₀*4)*U.card := many_fibers (by omega) hm₀ h₀ A D pairDir
    (fun yz h ↦ mem_image_of_mem _ h) hs hd' (fun u _ ↦ hdir u)
  refine ⟨A,U,?_,(card_filter_le ..).trans (hd'.trans (Nat.mul_le_mul_right _ (show M₀ ≤ C by dsimp [C]; omega))),
    hu'.trans (Nat.mul_le_mul_right _ (by dsimp [C]; omega)),?_⟩
  · intro yz h; obtain ⟨h₁',h₂',h₃',hz⟩ := ha h; refine ⟨h₁',h₂',h₃',hz.trans (Nat.mul_le_mul ?_ (card_le_card ?_))⟩
    · dsimp [C,K₀]; omega
    · intro x hx; exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
  · intro u hu
    have hh : n ≤ M*(fiber A pairDir u).card := (mem_filter.mp hu).2
    have hh' := hol_card hY iy A prop u
    refine ⟨hh.trans ((Nat.mul_le_mul_left _ hh').trans ?_), (card_image_le ..).trans ((hdir u).trans (Nat.mul_le_mul_right _ (by dsimp [C]; omega))),?_⟩
    · rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by dsimp [C]; omega)
    · intro h hh
      obtain ⟨yz,hyz,rfl⟩ := mem_image.mp hh
      obtain ⟨he,hu⟩ := mem_fiber.mp hyz
      have hnz : yz.1.2 ≠ yz.2.2 := fun hh ↦ (ha he).2.2.1 (iy (ha he).1 (ha he).2.1 hh)
      refine ⟨sub_ne_zero.mpr hnz.symm,?_⟩
      subst u
      have hh' := good_le_matches hX ib hnz
      exact (hg he).trans ((Nat.mul_le_mul_left _ hh').trans (by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by dsimp [C]; omega)))

end Scene4
#print axioms Scene4.extract
