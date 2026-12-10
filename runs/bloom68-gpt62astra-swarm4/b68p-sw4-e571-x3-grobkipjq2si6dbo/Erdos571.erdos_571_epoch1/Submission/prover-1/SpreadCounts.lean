import Submission.HeavyAPI
/-! Simple paths and extension-counting estimates for spread projections. -/
namespace Erdos571.Spread
open Heavy Finset Function SimpleGraph
open scoped Classical
variable {W : Type} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
noncomputable def paths (G : SimpleGraph W) (j : ℕ) : Finset (Seq W j) :=
  univ.filter fun p ↦ Follows G p ∧ Injective p
@[simp] theorem mem_paths {j} {p : Seq W j} : p ∈ paths G j ↔ Follows G p ∧ Injective p := by simp [paths]

private theorem segment_follows {m} {p : Seq W m} (hp : Follows G p) (o j : ℕ) (h : o+j ≤ m) :
    Follows G (Heavy.segment p o j h) := by
  intro i; exact hp ⟨o+i, by omega⟩
private theorem segment_inj {m} {p : Seq W m} (hp : Injective p) (o j : ℕ) (h : o+j ≤ m) :
    Injective (Heavy.segment p o j h) := by
  intro a b hab; apply Fin.ext; have := congrArg Fin.val (hp hab); simpa [Heavy.segment] using this
private theorem snoc_path {j : ℕ} {p : Seq W j} (hp : p ∈ paths G j) {z : W}
    (he : G.Adj (p (Fin.last j)) z) (hn : ∀ i, p i ≠ z) :
    Fin.snoc (α := fun _ ↦ W) p z ∈ paths G (j+1) := by
  rcases mem_paths.mp hp with ⟨hf, hi⟩
  apply mem_paths.mpr; constructor
  · intro i
    refine Fin.lastCases ?_ (fun a ↦ ?_) i
    · simpa only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc] using he
    · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hf a
  · intro a b
    refine Fin.lastCases ?_ (fun x ↦ ?_) a <;> refine Fin.lastCases ?_ (fun y ↦ ?_) b
    all_goals simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_inj, Fin.castSucc_ne_last,
      implies_true, imp_false]
    · exact fun e ↦ ((hn _).symm e).elim
    · exact hn _
    · exact fun h ↦ hi h

theorem count_paths_lower {m d q : ℕ} (hq : q+m ≤ d) (hmin : ∀ v, d ≤ G.degree v) :
    Fintype.card W * q^m ≤ (paths G m).card := by
  classical
  suffices ∀ l ≤ m, Fintype.card W * q^l ≤ (paths G l).card from this m le_rfl
  intro l; induction l with
  | zero =>
    intro _; simpa only [pow_zero, mul_one, ← card_univ] using
      (card_le_card_of_injOn (s := (univ : Finset W)) (t := paths G 0) (fun v _ ↦ v)
        (fun a _ ↦ mem_paths.mpr ⟨fun i ↦ i.elim0, fun i j _ ↦ by apply Fin.ext; omega⟩)
        (fun a _ b _ hab ↦ congrFun hab 0))
  | succ l ih =>
    intro hl
    have hs : q * (paths G l).card ≤ (paths G (l+1)).card := by
      let f : Seq W (l+1) → Seq W l := fun p ↦ fun i ↦ p i.castSucc
      apply mul_card_image_le_card_of_maps_to (f := f)
      · intro p hp
        exact mem_paths.mpr ⟨fun i ↦ (mem_paths.mp hp).1 i.castSucc,
          fun i j hij ↦ Fin.castSucc_inj.mp ((mem_paths.mp hp).2 hij)⟩
      · intro p hp
        let A := G.neighborFinset (p (Fin.last l)) \ univ.image p
        have hc : q ≤ A.card := by
          have := @card_le_card_sdiff_add_card _ (G.neighborFinset (p (Fin.last l))) (univ.image p) _
          rw [G.card_neighborFinset_eq_degree] at this
          have hi := card_image_le (s := (univ : Finset (Fin (l+1)))) (f := p)
          simp only [card_univ, Fintype.card_fin] at hi
          have := hmin (p (Fin.last l)); dsimp [A]; omega
        apply hc.trans (card_le_card_of_injOn (fun z ↦ Fin.snoc (α := fun _ ↦ W) p z) ?_ ?_)
        · intro z hz; rcases mem_sdiff.mp hz with ⟨he, hn⟩
          exact mem_filter.mpr ⟨snoc_path hp (G.mem_neighborFinset _ _ |>.mp he)
              (fun i hi ↦ hn (mem_image.mpr ⟨i,mem_univ _,hi⟩)), by funext i; exact Fin.snoc_castSucc ..⟩
        · intro x _ y _ hxy; simpa using congrFun hxy (Fin.last (l+1))
    have := Nat.mul_le_mul_left q (ih (by omega))
    rw [pow_succ]; nlinarith

/-- At most D extensions of a fixed window by one adjacent step on the right. -/
private lemma extend_right {m o j D : ℕ} (h : o+(j+1) ≤ m) (P : Finset (Seq W m))
    (hP : ∀ p ∈ P, Follows G p) (hD : ∀ v, G.degree v ≤ D) :
    (P.image (fun p ↦ Heavy.segment p o (j+1) h)).card ≤
    D * (P.image (fun p ↦ Heavy.segment p o j (by omega))).card := by
  classical
  let f : Seq W (j+1) → Seq W j := fun a i ↦ a i.castSucc
  let U := P.image fun p ↦ Heavy.segment p o (j+1) h
  let V := P.image fun p ↦ Heavy.segment p o j (by omega)
  change U.card ≤ D * V.card
  apply card_le_mul_card_image_of_maps_to (f := f)
  · intro a ha; obtain ⟨p,hp,rfl⟩ := mem_image.mp ha; exact mem_image.mpr ⟨p,hp,rfl⟩
  · intro b _
    apply le_trans (card_le_card_of_injOn (t := G.neighborFinset (b (Fin.last j)))
      (fun a ↦ a (Fin.last (j+1))) ?_ ?_) ((G.card_neighborFinset_eq_degree _).le.trans (hD _))
    · intro a ha; obtain ⟨h₁,h₂⟩ := mem_filter.mp ha; obtain ⟨p,hp,rfl⟩ := mem_image.mp h₁
      rw [← h₂]; apply (G.mem_neighborFinset _ _).mpr; exact (segment_follows (hP _ hp) o (j+1) h) (Fin.last j)
    · intro a ha a' ha' hl
      have eq := (mem_filter.mp ha).2.trans (mem_filter.mp ha').2.symm
      funext i; exact Fin.lastCases hl (fun t ↦ congrFun eq t) i

private lemma extend_left {m o j D : ℕ} (h : o+(j+1) ≤ m) (P : Finset (Seq W m))
    (hP : ∀ p ∈ P, Follows G p) (hD : ∀ v, G.degree v ≤ D) :
    (P.image (fun p ↦ Heavy.segment p o (j+1) h)).card ≤
    D * (P.image (fun p ↦ Heavy.segment p (o+1) j (by omega))).card := by
  classical
  let f : Seq W (j+1) → Seq W j := fun a i ↦ a i.succ
  let U := P.image fun p ↦ Heavy.segment p o (j+1) h
  let V := P.image fun p ↦ Heavy.segment p (o+1) j (by omega)
  change U.card ≤ D * V.card
  apply card_le_mul_card_image_of_maps_to (f := f)
  · intro a ha; obtain ⟨p,hp,rfl⟩ := mem_image.mp ha; apply mem_image.mpr ⟨p,hp,?_⟩
    funext i; dsimp [f,Heavy.segment]; congr 1; apply Fin.ext; dsimp; omega
  · intro b _
    apply le_trans (card_le_card_of_injOn (t := G.neighborFinset (b 0))
      (fun a ↦ a 0) ?_ ?_) ((G.card_neighborFinset_eq_degree _).le.trans (hD _))
    · intro a ha; obtain ⟨h₁,h₂⟩ := mem_filter.mp ha; obtain ⟨p,hp,rfl⟩ := mem_image.mp h₁
      rw [← h₂]; apply (G.mem_neighborFinset _ _).mpr; exact ((segment_follows (hP _ hp) o (j+1) h) 0).symm
    · intro a ha a' ha' hz
      have eq := (mem_filter.mp ha).2.trans (mem_filter.mp ha').2.symm
      funext i; exact Fin.cases hz (fun t ↦ congrFun eq t) i

/-- Bound arbitrary extensions of one contiguous subpath. -/
theorem count_segment_image {m o j D : ℕ} (h : o+j ≤ m) (P : Finset (Seq W m))
    (hP : ∀ p ∈ P, Follows G p) (hD : ∀ v, G.degree v ≤ D) :
    P.card ≤ D^(m-j) * (P.image (fun p ↦ Heavy.segment p o j h)).card := by
  classical
  suffices H : ∀ a b (hab : a+b ≤ m),
    P.card ≤ D^(m-b) * (P.image (fun p ↦ Heavy.segment p a b hab)).card from H o j h
  intro a b hab
  induction h : m-b generalizing a b with
  | zero =>
    have ha : a=0 := by omega
    have hb : b=m := by omega
    subst a; subst b
    have hi : (fun (p : Seq W m) ↦ Heavy.segment p 0 m (by omega)) = id := by
      funext p i; dsimp [Heavy.segment]; congr 1; apply Fin.ext; dsimp; omega
    rw [hi]; simp
  | succ z ih =>
    by_cases ha : a=0
    · subst a
      have hz : m-(b+1)=z := by omega
      have hb : 0+(b+1) ≤ m := by omega
      have hrec := ih 0 (b+1) hb hz
      have hext := extend_right hb P hP hD
      calc P.card ≤ D^z * (P.image (fun p ↦ Heavy.segment p 0 (b+1) hb)).card := hrec
           _ ≤ D^z * (D * (P.image (fun p ↦ Heavy.segment p 0 b hab)).card) := Nat.mul_le_mul_left _ hext
           _ = _ := by rw [pow_succ, mul_assoc]
    · obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
      have hz : m-(b+1)=z := by omega
      have hb : a+(b+1) ≤ m := by omega
      have hrec := ih a (b+1) hb hz
      have hext := extend_left hb P hP hD
      calc P.card ≤ D^z * (P.image (fun p ↦ Heavy.segment p a (b+1) hb)).card := hrec
           _ ≤ D^z * (D * (P.image (fun p ↦ Heavy.segment p (a+1) b hab)).card) := Nat.mul_le_mul_left _ hext
           _ = _ := by rw [pow_succ, mul_assoc]
end Erdos571.Spread
